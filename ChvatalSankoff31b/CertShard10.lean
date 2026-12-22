module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard10_c0 : checkRange mainTree 2204 27 = true := rfl
theorem shard10_c1 : checkRange mainTree 2231 28 = true := rfl
theorem shard10_c2 : checkRange mainTree 2259 27 = true := rfl
theorem shard10_c3 : checkRange mainTree 2286 28 = true := rfl
theorem shard10_c4 : checkRange mainTree 2314 27 = true := rfl
theorem shard10_c5 : checkRange mainTree 2341 28 = true := rfl
theorem shard10_c6 : checkRange mainTree 2369 27 = true := rfl
theorem shard10_c7 : checkRange mainTree 2396 28 = true := rfl

theorem shard10_ok : ∀ i, 2204 ≤ i → i < 2424 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 2231 then
    exact checkRange_sound shard10_c0 i (by omega) (by omega)
  else
  if h1 : i < 2259 then
    exact checkRange_sound shard10_c1 i (by omega) (by omega)
  else
  if h2 : i < 2286 then
    exact checkRange_sound shard10_c2 i (by omega) (by omega)
  else
  if h3 : i < 2314 then
    exact checkRange_sound shard10_c3 i (by omega) (by omega)
  else
  if h4 : i < 2341 then
    exact checkRange_sound shard10_c4 i (by omega) (by omega)
  else
  if h5 : i < 2369 then
    exact checkRange_sound shard10_c5 i (by omega) (by omega)
  else
  if h6 : i < 2396 then
    exact checkRange_sound shard10_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard10_c7 i (by omega) (by omega)

end ChvatalSankoff31b
