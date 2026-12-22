module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard03_c0 : checkRange mainTree 661 27 = true := rfl
theorem shard03_c1 : checkRange mainTree 688 28 = true := rfl
theorem shard03_c2 : checkRange mainTree 716 27 = true := rfl
theorem shard03_c3 : checkRange mainTree 743 28 = true := rfl
theorem shard03_c4 : checkRange mainTree 771 27 = true := rfl
theorem shard03_c5 : checkRange mainTree 798 28 = true := rfl
theorem shard03_c6 : checkRange mainTree 826 27 = true := rfl
theorem shard03_c7 : checkRange mainTree 853 28 = true := rfl

theorem shard03_ok : ∀ i, 661 ≤ i → i < 881 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 688 then
    exact checkRange_sound shard03_c0 i (by omega) (by omega)
  else
  if h1 : i < 716 then
    exact checkRange_sound shard03_c1 i (by omega) (by omega)
  else
  if h2 : i < 743 then
    exact checkRange_sound shard03_c2 i (by omega) (by omega)
  else
  if h3 : i < 771 then
    exact checkRange_sound shard03_c3 i (by omega) (by omega)
  else
  if h4 : i < 798 then
    exact checkRange_sound shard03_c4 i (by omega) (by omega)
  else
  if h5 : i < 826 then
    exact checkRange_sound shard03_c5 i (by omega) (by omega)
  else
  if h6 : i < 853 then
    exact checkRange_sound shard03_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard03_c7 i (by omega) (by omega)

end ChvatalSankoff31b
