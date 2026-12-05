"""Local settings shared by the command desk and the optional Windows samplers."""
import os
from pathlib import Path

TOOL_DIR = Path(__file__).resolve().parent
PROJECT = Path(os.environ.get("MATH_COMMAND_PROJECT", TOOL_DIR.parents[1])).resolve()
DATA = Path(os.environ.get("MATH_COMMAND_DATA", PROJECT / ".oma" / "research-command")).resolve()
HANDLE = os.environ.get("MATH_COMMAND_HANDLE", "balacccpbule-ux").lower()
RESEARCH_REPO = os.environ.get("MATH_COMMAND_REPOSITORY", HANDLE + "/left-to-solve-research")
