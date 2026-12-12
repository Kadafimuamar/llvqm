"""Check the exact interpreter and installed package versions for Python CI."""

import argparse
import platform
import re
import sys
from importlib.metadata import distributions
from pathlib import Path


def normalize(name):
    return re.sub(r"[-_.]+", "-", name).lower()


def read_lock(path):
    packages = {}
    for number, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.partition("#")[0].strip()
        if not line:
            continue
        pin = re.fullmatch(r"([\w.-]+)==([\w.!+-]+)", line, flags=re.ASCII)
        if pin is None:
            raise ValueError(f"{path}:{number} requires a package pinned with ==")
        name, version = pin.groups()
        name = normalize(name)
        if name in packages:
            raise ValueError(f"{path}:{number} repeats the pin for {name}")
        packages[name] = version
    return packages


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("requirements", type=Path, nargs="?")
    args = parser.parse_args()
    version_file = Path(__file__).resolve().parents[1] / ".python-version"
    expected_version = version_file.read_text(encoding="utf-8").strip()
    version = platform.python_version()
    if sys.implementation.name != "cpython" or version != expected_version:
        raise SystemExit(f"Expected CPython {expected_version}, got {sys.implementation.name} {version}")
    if sys.prefix == sys.base_prefix:
        raise SystemExit("Run this check inside a virtual environment")

    try:
        expected = read_lock(args.requirements) if args.requirements else {}
    except ValueError as error:
        raise SystemExit(str(error)) from error
    installed = {normalize(package.metadata["Name"]): package.version for package in distributions()}
    if args.requirements and "pip" not in expected:
        installed.pop("pip", None)
    missing = [f"{name}=={expected[name]}" for name in sorted(expected.keys() - installed.keys())]
    extra = [f"{name}=={installed[name]}" for name in sorted(installed.keys() - expected.keys())]
    wrong = [f"{name}=={installed[name]} (expected {expected[name]})"
             for name in sorted(installed.keys() & expected.keys()) if installed[name] != expected[name]]
    if missing or extra or wrong:
        raise SystemExit(f"Missing packages {missing}\nExtra packages {extra}\nVersion mismatches {wrong}")
    print(f"Verified CPython {version} and {len(expected)} locked packages.")


if __name__ == "__main__":
    main()
