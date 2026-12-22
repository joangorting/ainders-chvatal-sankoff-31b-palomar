module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard14_c0 : checkRange mainTree 3086 27 = true := rfl
theorem shard14_c1 : checkRange mainTree 3113 28 = true := rfl
theorem shard14_c2 : checkRange mainTree 3141 27 = true := rfl
theorem shard14_c3 : checkRange mainTree 3168 28 = true := rfl
theorem shard14_c4 : checkRange mainTree 3196 27 = true := rfl
theorem shard14_c5 : checkRange mainTree 3223 28 = true := rfl
theorem shard14_c6 : checkRange mainTree 3251 27 = true := rfl
theorem shard14_c7 : checkRange mainTree 3278 28 = true := rfl

theorem shard14_ok : ∀ i, 3086 ≤ i → i < 3306 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 3113 then
    exact checkRange_sound shard14_c0 i (by omega) (by omega)
  else
  if h1 : i < 3141 then
    exact checkRange_sound shard14_c1 i (by omega) (by omega)
  else
  if h2 : i < 3168 then
    exact checkRange_sound shard14_c2 i (by omega) (by omega)
  else
  if h3 : i < 3196 then
    exact checkRange_sound shard14_c3 i (by omega) (by omega)
  else
  if h4 : i < 3223 then
    exact checkRange_sound shard14_c4 i (by omega) (by omega)
  else
  if h5 : i < 3251 then
    exact checkRange_sound shard14_c5 i (by omega) (by omega)
  else
  if h6 : i < 3278 then
    exact checkRange_sound shard14_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard14_c7 i (by omega) (by omega)

end ChvatalSankoff31b
