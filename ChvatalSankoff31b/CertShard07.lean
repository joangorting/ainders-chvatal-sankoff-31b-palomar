module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard07_c0 : checkRange mainTree 1543 27 = true := rfl
theorem shard07_c1 : checkRange mainTree 1570 28 = true := rfl
theorem shard07_c2 : checkRange mainTree 1598 27 = true := rfl
theorem shard07_c3 : checkRange mainTree 1625 28 = true := rfl
theorem shard07_c4 : checkRange mainTree 1653 27 = true := rfl
theorem shard07_c5 : checkRange mainTree 1680 28 = true := rfl
theorem shard07_c6 : checkRange mainTree 1708 27 = true := rfl
theorem shard07_c7 : checkRange mainTree 1735 28 = true := rfl

theorem shard07_ok : ∀ i, 1543 ≤ i → i < 1763 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 1570 then
    exact checkRange_sound shard07_c0 i (by omega) (by omega)
  else
  if h1 : i < 1598 then
    exact checkRange_sound shard07_c1 i (by omega) (by omega)
  else
  if h2 : i < 1625 then
    exact checkRange_sound shard07_c2 i (by omega) (by omega)
  else
  if h3 : i < 1653 then
    exact checkRange_sound shard07_c3 i (by omega) (by omega)
  else
  if h4 : i < 1680 then
    exact checkRange_sound shard07_c4 i (by omega) (by omega)
  else
  if h5 : i < 1708 then
    exact checkRange_sound shard07_c5 i (by omega) (by omega)
  else
  if h6 : i < 1735 then
    exact checkRange_sound shard07_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard07_c7 i (by omega) (by omega)

end ChvatalSankoff31b
