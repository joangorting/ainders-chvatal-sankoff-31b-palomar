module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard23_c0 : checkRange mainTree 5070 27 = true := rfl
theorem shard23_c1 : checkRange mainTree 5097 28 = true := rfl
theorem shard23_c2 : checkRange mainTree 5125 27 = true := rfl
theorem shard23_c3 : checkRange mainTree 5152 28 = true := rfl
theorem shard23_c4 : checkRange mainTree 5180 27 = true := rfl
theorem shard23_c5 : checkRange mainTree 5207 28 = true := rfl
theorem shard23_c6 : checkRange mainTree 5235 27 = true := rfl
theorem shard23_c7 : checkRange mainTree 5262 28 = true := rfl

theorem shard23_ok : ∀ i, 5070 ≤ i → i < 5290 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 5097 then
    exact checkRange_sound shard23_c0 i (by omega) (by omega)
  else
  if h1 : i < 5125 then
    exact checkRange_sound shard23_c1 i (by omega) (by omega)
  else
  if h2 : i < 5152 then
    exact checkRange_sound shard23_c2 i (by omega) (by omega)
  else
  if h3 : i < 5180 then
    exact checkRange_sound shard23_c3 i (by omega) (by omega)
  else
  if h4 : i < 5207 then
    exact checkRange_sound shard23_c4 i (by omega) (by omega)
  else
  if h5 : i < 5235 then
    exact checkRange_sound shard23_c5 i (by omega) (by omega)
  else
  if h6 : i < 5262 then
    exact checkRange_sound shard23_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard23_c7 i (by omega) (by omega)

end ChvatalSankoff31b
