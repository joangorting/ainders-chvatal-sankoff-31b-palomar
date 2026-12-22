module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard06_c0 : checkRange mainTree 1322 27 = true := rfl
theorem shard06_c1 : checkRange mainTree 1349 28 = true := rfl
theorem shard06_c2 : checkRange mainTree 1377 27 = true := rfl
theorem shard06_c3 : checkRange mainTree 1404 28 = true := rfl
theorem shard06_c4 : checkRange mainTree 1432 28 = true := rfl
theorem shard06_c5 : checkRange mainTree 1460 27 = true := rfl
theorem shard06_c6 : checkRange mainTree 1487 28 = true := rfl
theorem shard06_c7 : checkRange mainTree 1515 28 = true := rfl

theorem shard06_ok : ∀ i, 1322 ≤ i → i < 1543 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 1349 then
    exact checkRange_sound shard06_c0 i (by omega) (by omega)
  else
  if h1 : i < 1377 then
    exact checkRange_sound shard06_c1 i (by omega) (by omega)
  else
  if h2 : i < 1404 then
    exact checkRange_sound shard06_c2 i (by omega) (by omega)
  else
  if h3 : i < 1432 then
    exact checkRange_sound shard06_c3 i (by omega) (by omega)
  else
  if h4 : i < 1460 then
    exact checkRange_sound shard06_c4 i (by omega) (by omega)
  else
  if h5 : i < 1487 then
    exact checkRange_sound shard06_c5 i (by omega) (by omega)
  else
  if h6 : i < 1515 then
    exact checkRange_sound shard06_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard06_c7 i (by omega) (by omega)

end ChvatalSankoff31b
