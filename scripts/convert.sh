#!/bin/zsh
# OCR the four PDFs with Marker 2.2.0 in accurate mode: every page is read by the Surya OCR 2.5 vision
# model, which Marker runs through llama.cpp's llama-server. About 13 s a page on an Apple-silicon Mac.
#
# Usage: MARKER=/path/to/marker_single LLAMA_CPP_BINARY=/path/to/llama-server [HF_HOME=/path/to/models] \
#          scripts/convert.sh OUT_DIR [I II III IV]
# Then run finish_markdown.py, add_figures.py, fix_citations.py and check_pages.py (see the README).
set -e
repo=${0:A:h:h}
out=${1:?usage: scripts/convert.sh OUT_DIR [I II III IV]}
shift
export LLAMA_CPP_BINARY
for n in ${@:-I II III IV}; do
  echo "$(date '+%H:%M:%S') start $n"
  "${MARKER:?set MARKER to marker_single}" "$repo/pdf/IUTch-$n.pdf" --output_dir "$out" \
    --output_format markdown --mode accurate --paginate_output
  echo "$(date '+%H:%M:%S') done $n"
done
