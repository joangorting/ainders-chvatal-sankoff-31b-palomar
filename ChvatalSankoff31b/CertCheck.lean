module

public import ChvatalSankoff31b.CertShard00
public import ChvatalSankoff31b.CertShard01
public import ChvatalSankoff31b.CertShard02
public import ChvatalSankoff31b.CertShard03
public import ChvatalSankoff31b.CertShard04
public import ChvatalSankoff31b.CertShard05
public import ChvatalSankoff31b.CertShard06
public import ChvatalSankoff31b.CertShard07
public import ChvatalSankoff31b.CertShard08
public import ChvatalSankoff31b.CertShard09
public import ChvatalSankoff31b.CertShard10
public import ChvatalSankoff31b.CertShard11
public import ChvatalSankoff31b.CertShard12
public import ChvatalSankoff31b.CertShard13
public import ChvatalSankoff31b.CertShard14
public import ChvatalSankoff31b.CertShard15
public import ChvatalSankoff31b.CertShard16
public import ChvatalSankoff31b.CertShard17
public import ChvatalSankoff31b.CertShard18
public import ChvatalSankoff31b.CertShard19
public import ChvatalSankoff31b.CertShard20
public import ChvatalSankoff31b.CertShard21
public import ChvatalSankoff31b.CertShard22
public import ChvatalSankoff31b.CertShard23
public import ChvatalSankoff31b.CertShard24
public import ChvatalSankoff31b.CertShard25
public import ChvatalSankoff31b.CertShard26
public import ChvatalSankoff31b.CertShard27
public import ChvatalSankoff31b.CertShard28
public import ChvatalSankoff31b.CertShard29
public import ChvatalSankoff31b.CertShard30
public import ChvatalSankoff31b.CertShard31

@[expose] public section

namespace ChvatalSankoff31b

theorem startCode_ok : (mainTree.getCodeVal certDepth 0).1 = packSt startSt := rfl

theorem all_states_ok : ∀ i < numStates, checkIdx mainTree i = true := by
  intro i hi
  unfold numStates at hi
  if h00 : i < 220 then
    exact shard00_ok i (by omega) (by omega)
  else
  if h01 : i < 440 then
    exact shard01_ok i (by omega) (by omega)
  else
  if h02 : i < 661 then
    exact shard02_ok i (by omega) (by omega)
  else
  if h03 : i < 881 then
    exact shard03_ok i (by omega) (by omega)
  else
  if h04 : i < 1102 then
    exact shard04_ok i (by omega) (by omega)
  else
  if h05 : i < 1322 then
    exact shard05_ok i (by omega) (by omega)
  else
  if h06 : i < 1543 then
    exact shard06_ok i (by omega) (by omega)
  else
  if h07 : i < 1763 then
    exact shard07_ok i (by omega) (by omega)
  else
  if h08 : i < 1983 then
    exact shard08_ok i (by omega) (by omega)
  else
  if h09 : i < 2204 then
    exact shard09_ok i (by omega) (by omega)
  else
  if h10 : i < 2424 then
    exact shard10_ok i (by omega) (by omega)
  else
  if h11 : i < 2645 then
    exact shard11_ok i (by omega) (by omega)
  else
  if h12 : i < 2865 then
    exact shard12_ok i (by omega) (by omega)
  else
  if h13 : i < 3086 then
    exact shard13_ok i (by omega) (by omega)
  else
  if h14 : i < 3306 then
    exact shard14_ok i (by omega) (by omega)
  else
  if h15 : i < 3527 then
    exact shard15_ok i (by omega) (by omega)
  else
  if h16 : i < 3747 then
    exact shard16_ok i (by omega) (by omega)
  else
  if h17 : i < 3967 then
    exact shard17_ok i (by omega) (by omega)
  else
  if h18 : i < 4188 then
    exact shard18_ok i (by omega) (by omega)
  else
  if h19 : i < 4408 then
    exact shard19_ok i (by omega) (by omega)
  else
  if h20 : i < 4629 then
    exact shard20_ok i (by omega) (by omega)
  else
  if h21 : i < 4849 then
    exact shard21_ok i (by omega) (by omega)
  else
  if h22 : i < 5070 then
    exact shard22_ok i (by omega) (by omega)
  else
  if h23 : i < 5290 then
    exact shard23_ok i (by omega) (by omega)
  else
  if h24 : i < 5510 then
    exact shard24_ok i (by omega) (by omega)
  else
  if h25 : i < 5731 then
    exact shard25_ok i (by omega) (by omega)
  else
  if h26 : i < 5951 then
    exact shard26_ok i (by omega) (by omega)
  else
  if h27 : i < 6172 then
    exact shard27_ok i (by omega) (by omega)
  else
  if h28 : i < 6392 then
    exact shard28_ok i (by omega) (by omega)
  else
  if h29 : i < 6613 then
    exact shard29_ok i (by omega) (by omega)
  else
  if h30 : i < 6833 then
    exact shard30_ok i (by omega) (by omega)
  else
    exact shard31_ok i (by omega) (by omega)

/-- Kernel-verified Collatz–Wielandt certificate specification for `S**^{red}(4,3)`. -/
theorem mainCertSpec : CertSpec mainTree :=
  certSpec_of_checkIdx startCode_ok all_states_ok

end ChvatalSankoff31b
