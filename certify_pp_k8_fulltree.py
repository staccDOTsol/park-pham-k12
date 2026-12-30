"""Emit the k8_fulltree certificate to stdout. All checks precede publication."""
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from pp_tree import main
    main("k8_fulltree")
