module

public import ChvatalSankoff31b.CertTable0
public import ChvatalSankoff31b.CertTable1
public import ChvatalSankoff31b.CertTable2
public import ChvatalSankoff31b.CertTable3
public import ChvatalSankoff31b.CertTable4
public import ChvatalSankoff31b.CertTable5
public import ChvatalSankoff31b.CertTable6
public import ChvatalSankoff31b.CertTable7

@[expose] public section

namespace ChvatalSankoff31b

/-- Depth-13 balanced certificate tree holding all `7,054` canonical `S**^{red}(4,3)` states,
positive Perron-Frobenius witness values `V_i`, and packed `(j, p)` transition hints. -/
def mainTree : CertTree :=
  .node
    (.node (.node certSub0 certSub4) (.node certSub2 certSub6))
    (.node (.node certSub1 certSub5) (.node certSub3 certSub7))

end ChvatalSankoff31b
