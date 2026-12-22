module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard24_c0 : checkRange mainTree 5290 27 = true := rfl
theorem shard24_c1 : checkRange mainTree 5317 28 = true := rfl
theorem shard24_c2 : checkRange mainTree 5345 27 = true := rfl
theorem shard24_c3 : checkRange mainTree 5372 28 = true := rfl
theorem shard24_c4 : checkRange mainTree 5400 27 = true := rfl
theorem shard24_c5 : checkRange mainTree 5427 28 = true := rfl
theorem shard24_c6 : checkRange mainTree 5455 27 = true := rfl
theorem shard24_c7 : checkRange mainTree 5482 28 = true := rfl

theorem shard24_ok : ∀ i, 5290 ≤ i → i < 5510 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 5317 then
    exact checkRange_sound shard24_c0 i (by omega) (by omega)
  else
  if h1 : i < 5345 then
    exact checkRange_sound shard24_c1 i (by omega) (by omega)
  else
  if h2 : i < 5372 then
    exact checkRange_sound shard24_c2 i (by omega) (by omega)
  else
  if h3 : i < 5400 then
    exact checkRange_sound shard24_c3 i (by omega) (by omega)
  else
  if h4 : i < 5427 then
    exact checkRange_sound shard24_c4 i (by omega) (by omega)
  else
  if h5 : i < 5455 then
    exact checkRange_sound shard24_c5 i (by omega) (by omega)
  else
  if h6 : i < 5482 then
    exact checkRange_sound shard24_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard24_c7 i (by omega) (by omega)

end ChvatalSankoff31b
