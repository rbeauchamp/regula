module

import Regula.VerifyShards

public def main (args : List String) : IO UInt32 :=
  Regula.VerifyShards.runWith Lean.versionString Lean.githash args
