module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard20_c0 : checkRange mainTree 4408 27 = true := rfl
theorem shard20_c1 : checkRange mainTree 4435 28 = true := rfl
theorem shard20_c2 : checkRange mainTree 4463 27 = true := rfl
theorem shard20_c3 : checkRange mainTree 4490 28 = true := rfl
theorem shard20_c4 : checkRange mainTree 4518 28 = true := rfl
theorem shard20_c5 : checkRange mainTree 4546 27 = true := rfl
theorem shard20_c6 : checkRange mainTree 4573 28 = true := rfl
theorem shard20_c7 : checkRange mainTree 4601 28 = true := rfl

theorem shard20_ok : ∀ i, 4408 ≤ i → i < 4629 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 4435 then
    exact checkRange_sound shard20_c0 i (by omega) (by omega)
  else
  if h1 : i < 4463 then
    exact checkRange_sound shard20_c1 i (by omega) (by omega)
  else
  if h2 : i < 4490 then
    exact checkRange_sound shard20_c2 i (by omega) (by omega)
  else
  if h3 : i < 4518 then
    exact checkRange_sound shard20_c3 i (by omega) (by omega)
  else
  if h4 : i < 4546 then
    exact checkRange_sound shard20_c4 i (by omega) (by omega)
  else
  if h5 : i < 4573 then
    exact checkRange_sound shard20_c5 i (by omega) (by omega)
  else
  if h6 : i < 4601 then
    exact checkRange_sound shard20_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard20_c7 i (by omega) (by omega)

end ChvatalSankoff31b
