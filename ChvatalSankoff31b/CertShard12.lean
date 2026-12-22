module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard12_c0 : checkRange mainTree 2645 27 = true := rfl
theorem shard12_c1 : checkRange mainTree 2672 28 = true := rfl
theorem shard12_c2 : checkRange mainTree 2700 27 = true := rfl
theorem shard12_c3 : checkRange mainTree 2727 28 = true := rfl
theorem shard12_c4 : checkRange mainTree 2755 27 = true := rfl
theorem shard12_c5 : checkRange mainTree 2782 28 = true := rfl
theorem shard12_c6 : checkRange mainTree 2810 27 = true := rfl
theorem shard12_c7 : checkRange mainTree 2837 28 = true := rfl

theorem shard12_ok : ∀ i, 2645 ≤ i → i < 2865 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 2672 then
    exact checkRange_sound shard12_c0 i (by omega) (by omega)
  else
  if h1 : i < 2700 then
    exact checkRange_sound shard12_c1 i (by omega) (by omega)
  else
  if h2 : i < 2727 then
    exact checkRange_sound shard12_c2 i (by omega) (by omega)
  else
  if h3 : i < 2755 then
    exact checkRange_sound shard12_c3 i (by omega) (by omega)
  else
  if h4 : i < 2782 then
    exact checkRange_sound shard12_c4 i (by omega) (by omega)
  else
  if h5 : i < 2810 then
    exact checkRange_sound shard12_c5 i (by omega) (by omega)
  else
  if h6 : i < 2837 then
    exact checkRange_sound shard12_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard12_c7 i (by omega) (by omega)

end ChvatalSankoff31b
