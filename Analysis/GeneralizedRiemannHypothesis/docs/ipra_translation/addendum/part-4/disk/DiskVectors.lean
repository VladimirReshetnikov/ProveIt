import DiskProgram
open DiskPort
namespace DiskVectors
set_option maxRecDepth 16384
def check (name : String) (a b : Nat) : IO Unit :=
  if a == b then pure () else throw (IO.userError ("mismatch in " ++ name))
def runChecks : IO Unit := do
  check "log_approx" (d_log_approx.run (Fin.cases 1 (Fin.cases 52 Fin.elim0))) 0
  check "log_approx" (d_log_approx.run (Fin.cases 2 (Fin.cases 168 Fin.elim0))) 1471514373907380
  check "log_approx" (d_log_approx.run (Fin.cases 5 (Fin.cases 592 Fin.elim0))) 29395497222136107959707164530255
  check "log_approx" (d_log_approx.run (Fin.cases 19 (Fin.cases 2005000 Fin.elim0))) 272113103767075104440515408100582186053322235949495709158528133897798363793573290595023079086918791818546354690627230246931464
  check "pi_approx" (d_pi_approx.run (Fin.cases 12 Fin.elim0)) 71273912568592675248839462930096911378676096749583790790379519660717055510
  check "pi_approx" (d_pi_approx.run (Fin.cases 33408 Fin.elim0)) 60933957709026761353321332783392986517706382632217602088850482047209077211083274787117546121705285599451388879193323423940924799372956744713485101104269230483072064824977394
  check "exp_approx" (d_exp_approx.run (Fin.cases 0 (Fin.cases 18 Fin.elim0))) 6
  check "exp_approx" (d_exp_approx.run (Fin.cases 24187 (Fin.cases 52 Fin.elim0))) 4250221
  check "exp_approx" (d_exp_approx.run (Fin.cases 7502 (Fin.cases 2208 Fin.elim0))) 301829159
  check "node" (d_node.run (Fin.cases 0 (Fin.cases 1 Fin.elim0))) 6
  check "node" (d_node.run (Fin.cases 1 (Fin.cases 1 Fin.elim0))) 9
  check "node" (d_node.run (Fin.cases 2 (Fin.cases 1 Fin.elim0))) 1
  check "node" (d_node.run (Fin.cases 3 (Fin.cases 1 Fin.elim0))) 2
  check "node" (d_node.run (Fin.cases 0 (Fin.cases 3 Fin.elim0))) 6
  check "node" (d_node.run (Fin.cases 1 (Fin.cases 3 Fin.elim0))) 10070
  check "node" (d_node.run (Fin.cases 2 (Fin.cases 3 Fin.elim0))) 445774
  check "node" (d_node.run (Fin.cases 3 (Fin.cases 3 Fin.elim0))) 9
  check "node" (d_node.run (Fin.cases 4 (Fin.cases 3 Fin.elim0))) 8728
  check "node" (d_node.run (Fin.cases 5 (Fin.cases 3 Fin.elim0))) 412043
  check "node" (d_node.run (Fin.cases 6 (Fin.cases 3 Fin.elim0))) 1
  check "node" (d_node.run (Fin.cases 7 (Fin.cases 3 Fin.elim0))) 7189
  check "node" (d_node.run (Fin.cases 8 (Fin.cases 3 Fin.elim0))) 392697
  check "node" (d_node.run (Fin.cases 9 (Fin.cases 3 Fin.elim0))) 2
  check "node" (d_node.run (Fin.cases 10 (Fin.cases 3 Fin.elim0))) 8455
  check "node" (d_node.run (Fin.cases 11 (Fin.cases 3 Fin.elim0))) 424824
  check "node" (d_node.run (Fin.cases 0 (Fin.cases 8 Fin.elim0))) 6
  check "node" (d_node.run (Fin.cases 1 (Fin.cases 8 Fin.elim0))) 262885705
  check "node" (d_node.run (Fin.cases 2 (Fin.cases 8 Fin.elim0))) 1347805
  check "node" (d_node.run (Fin.cases 3 (Fin.cases 8 Fin.elim0))) 480312789
  check "node" (d_node.run (Fin.cases 4 (Fin.cases 8 Fin.elim0))) 10093
  check "node" (d_node.run (Fin.cases 5 (Fin.cases 8 Fin.elim0))) 1008642205
  check "node" (d_node.run (Fin.cases 6 (Fin.cases 8 Fin.elim0))) 5842305
  check "node" (d_node.run (Fin.cases 7 (Fin.cases 8 Fin.elim0))) 2244121249
  check "node" (d_node.run (Fin.cases 8 (Fin.cases 8 Fin.elim0))) 9
  check "node" (d_node.run (Fin.cases 9 (Fin.cases 8 Fin.elim0))) 260702570
  check "node" (d_node.run (Fin.cases 10 (Fin.cases 8 Fin.elim0))) 1296342
  check "node" (d_node.run (Fin.cases 11 (Fin.cases 8 Fin.elim0))) 475122450
  check "node" (d_node.run (Fin.cases 12 (Fin.cases 8 Fin.elim0))) 8444
  check "node" (d_node.run (Fin.cases 13 (Fin.cases 8 Fin.elim0))) 997517394
  check "node" (d_node.run (Fin.cases 14 (Fin.cases 8 Fin.elim0))) 5596950
  check "node" (d_node.run (Fin.cases 15 (Fin.cases 8 Fin.elim0))) 2221621418
  check "node" (d_node.run (Fin.cases 16 (Fin.cases 8 Fin.elim0))) 1
  check "node" (d_node.run (Fin.cases 17 (Fin.cases 8 Fin.elim0))) 256368670
  check "node" (d_node.run (Fin.cases 18 (Fin.cases 8 Fin.elim0))) 1222778
  check "node" (d_node.run (Fin.cases 19 (Fin.cases 8 Fin.elim0))) 469526146
  check "node" (d_node.run (Fin.cases 20 (Fin.cases 8 Fin.elim0))) 7210
  check "node" (d_node.run (Fin.cases 21 (Fin.cases 8 Fin.elim0))) 990133466
  check "node" (d_node.run (Fin.cases 22 (Fin.cases 8 Fin.elim0))) 5472358
  check "node" (d_node.run (Fin.cases 23 (Fin.cases 8 Fin.elim0))) 2212212262
  check "node" (d_node.run (Fin.cases 24 (Fin.cases 8 Fin.elim0))) 2
  check "node" (d_node.run (Fin.cases 25 (Fin.cases 8 Fin.elim0))) 258560449
  check "node" (d_node.run (Fin.cases 26 (Fin.cases 8 Fin.elim0))) 1273861
  check "node" (d_node.run (Fin.cases 27 (Fin.cases 8 Fin.elim0))) 474690809
  check "node" (d_node.run (Fin.cases 28 (Fin.cases 8 Fin.elim0))) 8695
  check "node" (d_node.run (Fin.cases 29 (Fin.cases 8 Fin.elim0))) 1001183161
  check "node" (d_node.run (Fin.cases 30 (Fin.cases 8 Fin.elim0))) 5711237
  check "node" (d_node.run (Fin.cases 31 (Fin.cases 8 Fin.elim0))) 2234571649
  check "exact_fields" (d_exact_fields.run (Fin.cases 6063570307414479716 (Fin.cases 16 Fin.elim0))) 1
  check "word" (d_word.run (Fin.cases 6063570307414479716 (Fin.cases 0 Fin.elim0))) 1
  check "word" (d_word.run (Fin.cases 6063570307414479716 (Fin.cases 1 Fin.elim0))) 0
  check "word" (d_word.run (Fin.cases 6063570307414479716 (Fin.cases 2 Fin.elim0))) 18
  check "word" (d_word.run (Fin.cases 6063570307414479716 (Fin.cases 3 Fin.elim0))) 7
  check "word" (d_word.run (Fin.cases 6063570307414479716 (Fin.cases 4 Fin.elim0))) 1
  check "word" (d_word.run (Fin.cases 6063570307414479716 (Fin.cases 5 Fin.elim0))) 3
  check "word" (d_word.run (Fin.cases 6063570307414479716 (Fin.cases 6 Fin.elim0))) 2
  check "word" (d_word.run (Fin.cases 6063570307414479716 (Fin.cases 7 Fin.elim0))) 15
  check "word" (d_word.run (Fin.cases 6063570307414479716 (Fin.cases 8 Fin.elim0))) 4
  check "word" (d_word.run (Fin.cases 6063570307414479716 (Fin.cases 9 Fin.elim0))) 0
  check "word" (d_word.run (Fin.cases 6063570307414479716 (Fin.cases 10 Fin.elim0))) 0
  check "word" (d_word.run (Fin.cases 6063570307414479716 (Fin.cases 11 Fin.elim0))) 0
  check "word" (d_word.run (Fin.cases 6063570307414479716 (Fin.cases 12 Fin.elim0))) 1
  check "word" (d_word.run (Fin.cases 6063570307414479716 (Fin.cases 13 Fin.elim0))) 2
  check "word" (d_word.run (Fin.cases 6063570307414479716 (Fin.cases 14 Fin.elim0))) 2
  check "word" (d_word.run (Fin.cases 6063570307414479716 (Fin.cases 15 Fin.elim0))) 3
  check "valid_table" (d_valid_table.run (Fin.cases 6063570307414479716 (Fin.cases 1 (Fin.cases 1 Fin.elim0)))) 1
  check "sample" (d_sample.run (Fin.cases 6063570307414479716 (Fin.cases 1 (Fin.cases 1 (Fin.cases 1 (Fin.cases 149 (Fin.cases 1 (Fin.cases 52 Fin.elim0)))))))) 18926478
  check "sample" (d_sample.run (Fin.cases 6063570307414479716 (Fin.cases 1 (Fin.cases 1 (Fin.cases 1 (Fin.cases 149 (Fin.cases 2 (Fin.cases 52 Fin.elim0)))))))) 546218667575056523813713
  check "bad_disk" (d_bad_disk.run (Fin.cases 6063570307414479716 Fin.elim0)) 0
  check "exact_fields" (d_exact_fields.run (Fin.cases 5362280847559359417572 (Fin.cases 18 Fin.elim0))) 1
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 0 Fin.elim0))) 3
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 1 Fin.elim0))) 1
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 2 Fin.elim0))) 0
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 3 Fin.elim0))) 2
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 4 Fin.elim0))) 18
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 5 Fin.elim0))) 7
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 6 Fin.elim0))) 1
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 7 Fin.elim0))) 3
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 8 Fin.elim0))) 2
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 9 Fin.elim0))) 15
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 10 Fin.elim0))) 4
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 11 Fin.elim0))) 0
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 12 Fin.elim0))) 0
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 13 Fin.elim0))) 0
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 14 Fin.elim0))) 1
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 15 Fin.elim0))) 2
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 16 Fin.elim0))) 6
  check "word" (d_word.run (Fin.cases 5362280847559359417572 (Fin.cases 17 Fin.elim0))) 3
  check "valid_table" (d_valid_table.run (Fin.cases 5362280847559359417572 (Fin.cases 3 (Fin.cases 2 Fin.elim0)))) 1
  check "sample" (d_sample.run (Fin.cases 5362280847559359417572 (Fin.cases 3 (Fin.cases 2 (Fin.cases 0 (Fin.cases 149 (Fin.cases 3 (Fin.cases 52 Fin.elim0)))))))) 592764234270010787580017517670992314154793
  check "sample" (d_sample.run (Fin.cases 5362280847559359417572 (Fin.cases 3 (Fin.cases 2 (Fin.cases 0 (Fin.cases 149 (Fin.cases 6 (Fin.cases 52 Fin.elim0)))))))) 51529157604290530974241925188229023210028190557
  check "bad_disk" (d_bad_disk.run (Fin.cases 5362280847559359417572 Fin.elim0)) 0
  check "exact_fields" (d_exact_fields.run (Fin.cases 23173708579258100591964516 (Fin.cases 20 Fin.elim0))) 1
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 0 Fin.elim0))) 5
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 1 Fin.elim0))) 1
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 2 Fin.elim0))) 0
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 3 Fin.elim0))) 2
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 4 Fin.elim0))) 6
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 5 Fin.elim0))) 4
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 6 Fin.elim0))) 18
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 7 Fin.elim0))) 7
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 8 Fin.elim0))) 1
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 9 Fin.elim0))) 3
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 10 Fin.elim0))) 2
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 11 Fin.elim0))) 15
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 12 Fin.elim0))) 4
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 13 Fin.elim0))) 0
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 14 Fin.elim0))) 0
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 15 Fin.elim0))) 0
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 16 Fin.elim0))) 1
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 17 Fin.elim0))) 2
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 18 Fin.elim0))) 10
  check "word" (d_word.run (Fin.cases 23173708579258100591964516 (Fin.cases 19 Fin.elim0))) 3
  check "valid_table" (d_valid_table.run (Fin.cases 23173708579258100591964516 (Fin.cases 5 (Fin.cases 4 Fin.elim0)))) 1
  check "sample" (d_sample.run (Fin.cases 23173708579258100591964516 (Fin.cases 5 (Fin.cases 4 (Fin.cases 0 (Fin.cases 149 (Fin.cases 5 (Fin.cases 52 Fin.elim0)))))))) 233204855886157007999883193250001989775464621706265
  check "sample" (d_sample.run (Fin.cases 23173708579258100591964516 (Fin.cases 5 (Fin.cases 4 (Fin.cases 0 (Fin.cases 149 (Fin.cases 10 (Fin.cases 52 Fin.elim0)))))))) 255693844345248401081475152726441871848788084378870536898733
  check "bad_disk" (d_bad_disk.run (Fin.cases 23173708579258100591964516 Fin.elim0)) 0
  check "exact_fields" (d_exact_fields.run (Fin.cases 44074054996642202726692 (Fin.cases 19 Fin.elim0))) 1
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 0 Fin.elim0))) 4
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 1 Fin.elim0))) 1
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 2 Fin.elim0))) 0
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 3 Fin.elim0))) 1
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 4 Fin.elim0))) 0
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 5 Fin.elim0))) 18
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 6 Fin.elim0))) 7
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 7 Fin.elim0))) 1
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 8 Fin.elim0))) 3
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 9 Fin.elim0))) 2
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 10 Fin.elim0))) 15
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 11 Fin.elim0))) 4
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 12 Fin.elim0))) 0
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 13 Fin.elim0))) 0
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 14 Fin.elim0))) 0
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 15 Fin.elim0))) 1
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 16 Fin.elim0))) 2
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 17 Fin.elim0))) 8
  check "word" (d_word.run (Fin.cases 44074054996642202726692 (Fin.cases 18 Fin.elim0))) 3
  check "valid_table" (d_valid_table.run (Fin.cases 44074054996642202726692 (Fin.cases 4 (Fin.cases 2 Fin.elim0)))) 1
  check "sample" (d_sample.run (Fin.cases 44074054996642202726692 (Fin.cases 4 (Fin.cases 2 (Fin.cases 1 (Fin.cases 149 (Fin.cases 4 (Fin.cases 52 Fin.elim0)))))))) 165804887450475995744528318396705
  check "sample" (d_sample.run (Fin.cases 44074054996642202726692 (Fin.cases 4 (Fin.cases 2 (Fin.cases 1 (Fin.cases 149 (Fin.cases 8 (Fin.cases 52 Fin.elim0)))))))) 10039853660238528455190151322951769
  check "bad_disk" (d_bad_disk.run (Fin.cases 44074054996642202726692 Fin.elim0)) 0
  check "valid_table" (d_valid_table.run (Fin.cases 168121882278579364 (Fin.cases 4 (Fin.cases 2 Fin.elim0)))) 0
  check "bad_disk" (d_bad_disk.run (Fin.cases 168121882278579364 Fin.elim0)) 0
  check "valid_table" (d_valid_table.run (Fin.cases 1381318614320106692 (Fin.cases 5 (Fin.cases 4 Fin.elim0)))) 0
  check "bad_disk" (d_bad_disk.run (Fin.cases 1381318614320106692 Fin.elim0)) 0
  check "bad_disk" (d_bad_disk.run (Fin.cases 0 Fin.elim0)) 0
  check "bad_disk" (d_bad_disk.run (Fin.cases 1 Fin.elim0)) 0
  check "bad_disk" (d_bad_disk.run (Fin.cases 2 Fin.elim0)) 0
  check "bad_disk" (d_bad_disk.run (Fin.cases 3 Fin.elim0)) 0
  check "bad_disk" (d_bad_disk.run (Fin.cases 6 Fin.elim0)) 0
  check "bad_disk" (d_bad_disk.run (Fin.cases 14 Fin.elim0)) 0
  check "bad_disk" (d_bad_disk.run (Fin.cases 97 Fin.elim0)) 0
  check "bad_disk" (d_bad_disk.run (Fin.cases 9999 Fin.elim0)) 0
  check "bad_disk" (d_bad_disk.run (Fin.cases 131071 Fin.elim0)) 0
  check "panel" (d_panel.run (Fin.cases 416101996026530910984063747110 (Fin.cases 1 (Fin.cases 1 (Fin.cases 1 (Fin.cases 1273433811 (Fin.cases 2208 (Fin.cases 161596 (Fin.cases 1 (Fin.cases 32 (Fin.cases 32 (Fin.cases 592 (Fin.cases 0 (Fin.cases 232290826688 Fin.elim0)))))))))))))) 1
  check "panel" (d_panel.run (Fin.cases 416101996026530910984063747110 (Fin.cases 1 (Fin.cases 1 (Fin.cases 1 (Fin.cases 1273433811 (Fin.cases 2208 (Fin.cases 161596 (Fin.cases 1 (Fin.cases 32 (Fin.cases 32 (Fin.cases 592 (Fin.cases 32 (Fin.cases 232290826688 Fin.elim0)))))))))))))) 0
  check "panel" (d_panel.run (Fin.cases 416101996026530910984063747110 (Fin.cases 1 (Fin.cases 1 (Fin.cases 1 (Fin.cases 1273433811 (Fin.cases 2208 (Fin.cases 161596 (Fin.cases 1 (Fin.cases 32 (Fin.cases 32 (Fin.cases 592 (Fin.cases 64 (Fin.cases 232290826688 Fin.elim0)))))))))))))) 0
  IO.println "Passed all exact Lean/reference vectors."
#eval runChecks
end DiskVectors
