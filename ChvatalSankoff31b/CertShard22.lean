module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard22_c0 : checkRange mainTree 4849 27 = true := rfl
theorem shard22_c1 : checkRange mainTree 4876 28 = true := rfl
theorem shard22_c2 : checkRange mainTree 4904 27 = true := rfl
theorem shard22_c3 : checkRange mainTree 4931 28 = true := rfl
theorem shard22_c4 : checkRange mainTree 4959 28 = true := rfl
theorem shard22_c5 : checkRange mainTree 4987 27 = true := rfl
theorem shard22_c6 : checkRange mainTree 5014 28 = true := rfl
theorem shard22_c7 : checkRange mainTree 5042 28 = true := rfl

theorem shard22_ok : ∀ i, 4849 ≤ i → i < 5070 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 4876 then
    exact checkRange_sound shard22_c0 i (by omega) (by omega)
  else
  if h1 : i < 4904 then
    exact checkRange_sound shard22_c1 i (by omega) (by omega)
  else
  if h2 : i < 4931 then
    exact checkRange_sound shard22_c2 i (by omega) (by omega)
  else
  if h3 : i < 4959 then
    exact checkRange_sound shard22_c3 i (by omega) (by omega)
  else
  if h4 : i < 4987 then
    exact checkRange_sound shard22_c4 i (by omega) (by omega)
  else
  if h5 : i < 5014 then
    exact checkRange_sound shard22_c5 i (by omega) (by omega)
  else
  if h6 : i < 5042 then
    exact checkRange_sound shard22_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard22_c7 i (by omega) (by omega)

end ChvatalSankoff31b
