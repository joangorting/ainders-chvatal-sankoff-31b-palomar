module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard28_c0 : checkRange mainTree 6172 27 = true := rfl
theorem shard28_c1 : checkRange mainTree 6199 28 = true := rfl
theorem shard28_c2 : checkRange mainTree 6227 27 = true := rfl
theorem shard28_c3 : checkRange mainTree 6254 28 = true := rfl
theorem shard28_c4 : checkRange mainTree 6282 27 = true := rfl
theorem shard28_c5 : checkRange mainTree 6309 28 = true := rfl
theorem shard28_c6 : checkRange mainTree 6337 27 = true := rfl
theorem shard28_c7 : checkRange mainTree 6364 28 = true := rfl

theorem shard28_ok : ∀ i, 6172 ≤ i → i < 6392 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 6199 then
    exact checkRange_sound shard28_c0 i (by omega) (by omega)
  else
  if h1 : i < 6227 then
    exact checkRange_sound shard28_c1 i (by omega) (by omega)
  else
  if h2 : i < 6254 then
    exact checkRange_sound shard28_c2 i (by omega) (by omega)
  else
  if h3 : i < 6282 then
    exact checkRange_sound shard28_c3 i (by omega) (by omega)
  else
  if h4 : i < 6309 then
    exact checkRange_sound shard28_c4 i (by omega) (by omega)
  else
  if h5 : i < 6337 then
    exact checkRange_sound shard28_c5 i (by omega) (by omega)
  else
  if h6 : i < 6364 then
    exact checkRange_sound shard28_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard28_c7 i (by omega) (by omega)

end ChvatalSankoff31b
