// Use ISL's schedule reader, including its YAML grammar and band option semantics.
#include <iostream>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
#include <isl/cpp.h>
#include <isl/aff.h>
#include <isl/schedule_node.h>
#include <isl/stream.h>
#include <isl/version.h>

using namespace isl;
using std::cout;
using std::string;

// Emit preorder records. All fields are single-line ISL values or integers.
static void visit(const schedule_node &node, int depth = 0) {
  if (depth > 128)
    throw std::invalid_argument("ISL schedule too deep");
  if (node.isa<schedule_node_domain>()) {
    cout << "domain\n" << node.as<schedule_node_domain>().domain() << '\n';
  } else if (node.isa<schedule_node_band>()) {
    auto band = node.as<schedule_node_band>();
    auto map = manage(isl_schedule_node_band_get_partial_schedule_union_map(node.get()));
    auto options = band.ast_build_options();
    cout << "band\n" << map << '\n' << band.permutable() << '\n';
    for (unsigned i = 0; i < band.n_member(); ++i)
      cout << band.member_get_coincident(i);
    cout << '\n';
    if (!options.is_empty())
      cout << options;
    cout << '\n';
  } else if (node.isa<schedule_node_mark>()) {
    auto name = manage(isl_schedule_node_mark_get_id(node.get())).name();
    if (name.find_first_of("\r\n") != string::npos)
      throw std::invalid_argument("multiline ISL mark");
    cout << "mark\n" << name << '\n';
  } else if (node.isa<schedule_node_filter>()) {
    cout << "filter\n" << node.as<schedule_node_filter>().filter() << '\n';
  } else if (node.isa<schedule_node_sequence>() || node.isa<schedule_node_set>()) {
    cout << (node.isa<schedule_node_sequence>() ? "sequence\n" : "set\n");
    cout << node.n_children() << '\n';
  } else if (node.isa<schedule_node_leaf>()) {
    cout << "leaf\n";
  } else if (node.isa<schedule_node_context>()) {
    cout << "context\n" << manage(isl_schedule_node_context_get_context(node.get())) << '\n';
  } else if (node.isa<schedule_node_guard>()) {
    cout << "guard\n" << manage(isl_schedule_node_guard_get_guard(node.get())) << '\n';
  } else if (node.isa<schedule_node_expansion>()) {
    auto contraction = manage(isl_schedule_node_expansion_get_contraction(node.get()));
    cout << "expansion\n" << contraction << '\n'
         << manage(isl_union_map_from_union_pw_multi_aff(contraction.release())) << '\n'
         << manage(isl_schedule_node_expansion_get_expansion(node.get())) << '\n';
  } else if (node.isa<schedule_node_extension>()) {
    cout << "extension\n" << manage(isl_schedule_node_extension_get_extension(node.get())) << '\n';
  } else {
    throw std::invalid_argument("unknown ISL schedule node");
  }
  for (unsigned i = 0; i < node.n_children(); ++i)
    visit(node.child(i), depth + 1);
}

static schedule read_schedule(ctx context, const string &text) {
  std::unique_ptr<isl_stream, decltype(&isl_stream_free)> stream(
      isl_stream_new_str(context.get(), text.c_str()), isl_stream_free);
  if (!stream)
    throw std::invalid_argument("invalid ISL stream");
  auto tree = manage(isl_stream_read_schedule(stream.get()));
  if (tree.is_null() || isl_stream_is_empty(stream.get()) != 1)
    throw std::invalid_argument("expected one ISL schedule");
  return tree;
}

static void run(ctx context, const string &mode) {
  if (mode == "flow") {
    auto relation = [&]() {
      string line;
      std::getline(std::cin, line);
      return union_map(context, line);
    };
    auto reads = relation(), writes = relation(), possible = relation();
    auto flow = union_access_info(reads).set_must_source(writes)
                    .set_may_source(possible).set_schedule_map(relation()).compute_flow();
    cout << flow.full_must_dependence() << '\n' << flow.full_may_dependence() << '\n'
         << flow.must_no_source() << '\n' << flow.may_no_source() << '\n';
    return;
  }
  std::ostringstream input;
  input << std::cin.rdbuf();
  if (mode == "band") {
    cout << union_map(context, input.str()).as_multi_union_pw_aff();
    return;
  }
  auto tree = read_schedule(context, input.str());
  if (mode == "decode") {
    visit(tree.root());
  } else if (mode == "map") {
    isl_options_set_schedule_separate_components(context.get(), 1);
    cout << tree.map().intersect_domain(tree.domain());
  } else if (mode == "canonical") {
    std::ostringstream out;
    out << tree;
    auto parsed = read_schedule(context, out.str());
    if (isl_schedule_plain_is_equal(tree.get(), parsed.get()) != isl_bool_true)
      throw std::invalid_argument("ISL schedule changed during serialization");
    cout << out.str();
  } else {
    throw std::invalid_argument("unknown ISL adapter operation");
  }
}

int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  std::unique_ptr<isl_ctx, decltype(&isl_ctx_free)> context(isl_ctx_alloc(), isl_ctx_free);
  try {
    run(context.get(), argv[1]);
  } catch (const std::exception &error) {
    std::cerr << isl_version() << ": " << error.what() << '\n';
    return 1;
  }
}
