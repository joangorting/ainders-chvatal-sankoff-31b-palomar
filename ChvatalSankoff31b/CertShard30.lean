module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard30_c0 : checkRange mainTree 6613 27 = true := rfl
theorem shard30_c1 : checkRange mainTree 6640 28 = true := rfl
theorem shard30_c2 : checkRange mainTree 6668 27 = true := rfl
theorem shard30_c3 : checkRange mainTree 6695 28 = true := rfl
theorem shard30_c4 : checkRange mainTree 6723 27 = true := rfl
theorem shard30_c5 : checkRange mainTree 6750 28 = true := rfl
theorem shard30_c6 : checkRange mainTree 6778 27 = true := rfl
theorem shard30_c7 : checkRange mainTree 6805 28 = true := rfl

theorem shard30_ok : ∀ i, 6613 ≤ i → i < 6833 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 6640 then
    exact checkRange_sound shard30_c0 i (by omega) (by omega)
  else
  if h1 : i < 6668 then
    exact checkRange_sound shard30_c1 i (by omega) (by omega)
  else
  if h2 : i < 6695 then
    exact checkRange_sound shard30_c2 i (by omega) (by omega)
  else
  if h3 : i < 6723 then
    exact checkRange_sound shard30_c3 i (by omega) (by omega)
  else
  if h4 : i < 6750 then
    exact checkRange_sound shard30_c4 i (by omega) (by omega)
  else
  if h5 : i < 6778 then
    exact checkRange_sound shard30_c5 i (by omega) (by omega)
  else
  if h6 : i < 6805 then
    exact checkRange_sound shard30_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard30_c7 i (by omega) (by omega)

end ChvatalSankoff31b
