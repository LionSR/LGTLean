#!/bin/bash
# full diagnostics of LGTLean, without the import notes
sed 's/\r/\n/g' "$1" | awk '/^(error|warning|info): /{p = ($0 ~ /^(error|warning): .*LGTLean/ && $0 !~ /module system/)} /^(✔|⚠|✖|trace:|Build|Some)/{p=0} p'
