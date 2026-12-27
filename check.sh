#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
out=.lake/build/lib/lean
mkdir -p "$out/MorseLean"
lean --version
for module in Basic Identities Translation Dyadic Cubic Expansion Congruences Model Edge Integral Partition Simplicity Reciprocal Counts Values Relative Peaks Distances Separation IntegralJets JetBounds Plateau ClosePair FarPair ResidueValues SecondDigit FrobeniusPeriod Recovery ModFourJets Value17 Assembly FourMorse QuadraticTrace MeanJets MeanFormula LocalMean CompareMeans Tower Saturated Centers CenterCore Horner PairCore LocalDigits LemmaThree SplitDigit PairValues SquareCompare Packets Conclusion; do
  echo "Checking $module"
  lean -DwarningAsError=true -o "$out/MorseLean/$module.olean" "MorseLean/$module.lean"
done
lean -DwarningAsError=true -o "$out/MorseLean.olean" MorseLean.lean
lean -DwarningAsError=true Audit.lean
