module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard31_c0 : checkRange mainTree 6833 27 = true := rfl
theorem shard31_c1 : checkRange mainTree 6860 28 = true := rfl
theorem shard31_c2 : checkRange mainTree 6888 27 = true := rfl
theorem shard31_c3 : checkRange mainTree 6915 28 = true := rfl
theorem shard31_c4 : checkRange mainTree 6943 28 = true := rfl
theorem shard31_c5 : checkRange mainTree 6971 27 = true := rfl
theorem shard31_c6 : checkRange mainTree 6998 28 = true := rfl
theorem shard31_c7 : checkRange mainTree 7026 28 = true := rfl

theorem shard31_ok : ∀ i, 6833 ≤ i → i < 7054 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 6860 then
    exact checkRange_sound shard31_c0 i (by omega) (by omega)
  else
  if h1 : i < 6888 then
    exact checkRange_sound shard31_c1 i (by omega) (by omega)
  else
  if h2 : i < 6915 then
    exact checkRange_sound shard31_c2 i (by omega) (by omega)
  else
  if h3 : i < 6943 then
    exact checkRange_sound shard31_c3 i (by omega) (by omega)
  else
  if h4 : i < 6971 then
    exact checkRange_sound shard31_c4 i (by omega) (by omega)
  else
  if h5 : i < 6998 then
    exact checkRange_sound shard31_c5 i (by omega) (by omega)
  else
  if h6 : i < 7026 then
    exact checkRange_sound shard31_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard31_c7 i (by omega) (by omega)

end ChvatalSankoff31b
