#!/bin/sh
set -e

nix run nixpkgs#sbcl -- --script solution-wrapper.lisp
