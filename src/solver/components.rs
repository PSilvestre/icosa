//! Strongly connected components for integer difference graphs and scheduling.

fn finish(graph: &[Vec<usize>], roots: impl Iterator<Item = usize>) -> Vec<usize> {
    let mut seen = vec![false; graph.len()];
    let mut order = Vec::with_capacity(graph.len());
    let mut stack = Vec::new();
    for root in roots {
        stack.push((root, false));
        while let Some((i, done)) = stack.pop() {
            if done {
                order.push(i);
            } else if !std::mem::replace(&mut seen[i], true) {
                stack.push((i, true));
                stack.extend(graph[i].iter().map(|&j| (j, false)));
            }
        }
    }
    order
}

/// Iterative Kosaraju traversal. Return component IDs in topological order.
pub(crate) fn components(n: usize, edges: impl IntoIterator<Item = (usize, usize)>) -> Vec<usize> {
    let mut forward = vec![vec![]; n];
    let mut backward = forward.clone();
    for (a, b) in edges {
        forward[a].push(b);
        backward[b].push(a);
    }
    let mut ids = vec![usize::MAX; n];
    let mut count = 0;
    let mut stack = Vec::new();
    for i in finish(&forward, 0..n).into_iter().rev() {
        if ids[i] != usize::MAX {
            continue;
        }
        stack.push(i);
        ids[i] = count;
        while let Some(u) = stack.pop() {
            for &v in &backward[u] {
                if ids[v] == usize::MAX {
                    ids[v] = count;
                    stack.push(v);
                }
            }
        }
        count += 1;
    }
    ids
}
