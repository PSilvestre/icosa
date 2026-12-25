"""Exercise the exported RNN viewer and optionally record its README animation."""

import argparse
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from playwright.sync_api import expect, sync_playwright


def _check(page):
    price = page.get_by_role("slider")
    steps = page.locator(".track button")
    expect(steps).to_have_count(12)
    expect(page.locator("#check")).to_contain_text("132 orders ranked")
    for width in (1440, 1024, 768, 390, 320):
        page.set_viewport_size({"width": width, "height": 900})
        price.press("Home")
        for value in range(9):
            if value:
                price.press("ArrowRight")
            assert float(price.input_value()) == value / 4
            assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
            order = "".join(s[0] for s in steps.all_text_contents())
            if value in (1, 4, 8):
                expected, peak, loads = {
                    1: ("AABBAABBAABB", "256 KiB", "6"),
                    4: ("AAABBBAAABBB", "384 KiB", "4"),
                    8: ("AAAAAABBBBBB", "768 KiB", "2"),
                }[value]
                assert order == expected
                expect(page.locator("#peak")).to_have_text(peak)
                expect(page.locator("#copies")).to_have_text(loads)
    steps.last.click()
    expect(page.locator("#bank")).to_have_text("Layer B · Load 2")
    expect(page.locator("#live")).to_have_text("128 KiB")
    page.get_by_role("button", name="Play").click()
    expect(page.locator("#counter")).to_have_text("Call 2 of 12")
    page.get_by_role("button", name="Pause").click()
    steps.nth(5).click()
    expect(page.locator("#live")).to_have_text("768 KiB")
    page.locator("summary").click()
    expect(page.locator("pre")).to_contain_text("icosa.rank(")


def _capture(page, directory):
    page.evaluate("draw(report, 24)")
    page.screenshot(path="docs/rnn.png")
    for frame in range(250):
        page.evaluate("t => draw(report, t)", frame / 10)
        page.screenshot(path=directory / f"{frame:03}.png")
    subprocess.run(
        [
            "ffmpeg",
            "-v",
            "error",
            "-y",
            "-framerate",
            "10",
            "-i",
            str(directory / "%03d.png"),
            "-c:v",
            "libwebp_anim",
            "-lossless",
            "1",
            "-loop",
            "0",
            "docs/rnn.webp",
        ],
        check=True,
    )


def _story(page):
    page.set_viewport_size({"width": 960, "height": 540})
    data = page.evaluate("report")
    page.goto("about:blank")
    page.set_content(
        """<style>body{margin:0} #logo svg{position:absolute;right:44px;top:46px;width:108px;height:auto}</style>
        <svg id="frame" width="960" height="540"></svg>
        <div id="logo">"""
        + Path("docs/logo-dark.svg").read_text()
        + "</div>"
    )
    page.evaluate("data => window.report = data", data)
    page.add_script_tag(path="tools/rnn_story.js")

    for time, objective, result in [
        (4, "icosa.rank(json.dumps(request))", "128 KiB"),
        (9.5, "minimize(peak, copied)", "768 KiB"),
        (14.5, "minimize(copied)", "256 KiB"),
        (20, 'minimize({"sum": [peak, copied]})', "512 KiB"),
        (24, "identical outputs", "896 KiB"),
    ]:
        page.evaluate("t => draw(report, t)", time)
        expect(page.locator("#frame")).to_contain_text(objective)
        expect(page.locator("#frame")).to_contain_text(result)
        assert page.evaluate("""() => {
            const logo = document.querySelector('#logo svg').getBoundingClientRect();
            return [...document.querySelectorAll('#frame text')].every(e => {
                const r = e.getBoundingClientRect();
                return r.x >= 0 && r.right <= innerWidth && r.y >= 0 && r.bottom <= innerHeight
                    && (r.top > logo.bottom || r.right < logo.left);
            });
        }""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", action="store_true", help="Record the README with FFmpeg"
    )
    args = parser.parse_args()
    with sync_playwright() as pw:
        channel = "chrome" if shutil.which("google-chrome") else "chromium"
        browser = pw.chromium.launch(channel=channel)
        page = browser.new_page(reduced_motion="reduce")
        errors = []
        page.on("pageerror", lambda error: errors.append(str(error)))
        page.goto(Path("target/rnn/index.html").resolve().as_uri())
        _check(page)
        _story(page)
        if args.write:
            with TemporaryDirectory(dir="target") as tmp:
                _capture(page, Path(tmp))
        browser.close()
        if errors:
            raise RuntimeError(errors)
        print("Checked five widths, nine prices and all five animation scenes.")


if __name__ == "__main__":
    main()
