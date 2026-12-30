"""Emit all witnesses for the K=7 bit-length partition on stdout.

Individual roots 2..79 and grouped ranks 80..2^37-1 use the adaptive
deadline DP. See COVERAGE.md for the two tails and the scope of the
numerical checks. The hypergraph reduction is a written argument.
"""
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from pp_tree import main
    main("k7_fulltree_exact")
