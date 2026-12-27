From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExAluTree HumaDutExAluLogic HumaDutExAluSelect
  HumaDutExAluDecode HumaDutExMulWinner.
From Huma Require Import HumaDutExAluDecodeBus HumaDutExAluCore HumaDutExAluRows1
  HumaDutExAluUnit1 HumaDutExAluControl1.
From Huma Require Import HumaDutExAluDecoderCheck.
Module ExAluDecoder1.
Import ExAluDecode ExAluDecodeBus.
Definition spec1 := Spec (L 236743 849 771) (L 236744 849 772) (L 236749 849 777) (L 236747 849 775) (L 236756 849 784).
Definition n54072 := Eq (L 54072 7 639) Uop 1.
Definition n54076 := Eq (L 54076 7 613) Function3 0.
Definition n54078 := Eq (L 54078 7 615) Function3 2.
Definition n54091 := Eq (L 54091 7 627) Function7 16.
Definition n54075 := Neg (L 54075 7 611) (Input Immediate).
Definition n54092 := Gate (L 54092 26 59) true n54091 n54075.
Definition n54141 := Gate (L 54141 93 151) true n54078 n54092.
Definition n54142 := Gate (L 54142 103 1143) false n54076 n54141.
Definition n54080 := Eq (L 54080 7 617) Function3 4.
Definition n54143 := Gate (L 54143 93 152) true n54080 n54092.
Definition n54144 := Gate (L 54144 107 868) false n54142 n54143.
Definition n54082 := Eq (L 54082 7 619) Function3 6.
Definition n54145 := Gate (L 54145 93 153) true n54082 n54092.
Definition n54146 := Gate (L 54146 114 531) false n54144 n54145.
Definition n54074 := Eq (L 54074 7 640) Uop 16.
Definition n54222 := Neg (L 54222 27 32) n54074.
Definition n54147 := Gate (L 54147 26 39) true n54076 (Input Alternate).
Definition n54148 := Gate (L 54148 93 139) true n54147 n54075.
Definition n54173 := Gate (L 54173 26 43) false n54080 n54082.
Definition n54149 := Gate (L 54149 93 154) true n54092 n54173.
Definition n54150 := Gate (L 54150 26 42) false n54078 n54082.
Definition n54151 := Gate (L 54151 93 155) true n54092 n54150.
Definition n54101 := Eq (L 54101 7 628) Function7 5.
Definition n54093 := Gate (L 54093 26 60) true n54101 n54075.
Definition n54163 := Gate (L 54163 93 158) false n54092 n54093.
Definition n54160 := Neg (L 54160 103 1145) n54163.
Definition n54152 := Gate (L 54152 107 869) true n54078 n54160.
Definition n54079 := Eq (L 54079 7 616) Function3 3.
Definition n54153 := Neg (L 54153 93 157) n54093.
Definition n54155 := Gate (L 54155 103 1144) true n54079 n54153.
Definition n54083 := Eq (L 54083 7 620) Function3 7.
Definition n54139 := Eq (L 54139 7 630) Function7 4.
Definition n54094 := Gate (L 54094 26 62) true n54139 n54075.
Definition n54156 := Gate (L 54156 93 163) false n54093 n54094.
Definition n54157 := Neg (L 54157 103 1147) n54156.
Definition n54158 := Gate (L 54158 107 872) true n54083 n54157.
Definition n54077 := Eq (L 54077 7 614) Function3 1.
Definition n54085 := Eq (L 54085 7 622) Function7 36.
Definition n54097 := Gate (L 54097 26 47) true n54077 n54085.
Definition n54159 := Gate (L 54159 114 534) false n54158 n54097.
Definition n54161 := Gate (L 54161 107 870) true n54082 n54160.
Definition n54086 := Eq (L 54086 7 623) Function7 20.
Definition n54098 := Gate (L 54098 26 49) true n54077 n54086.
Definition n54162 := Gate (L 54162 114 532) false n54161 n54098.
Definition n54164 := Gate (L 54164 103 1146) false n54163 n54094.
Definition n54165 := Neg (L 54165 107 871) n54164.
Definition n54166 := Gate (L 54166 114 533) true n54080 n54165.
Definition n54087 := Eq (L 54087 7 624) Function7 52.
Definition n54100 := Gate (L 54100 26 52) true n54077 n54087.
Definition n54167 := Gate (L 54167 118 346) false n54166 n54100.
Definition n54089 := Eq (L 54089 7 626) Function7 32.
Definition n54090 := Gate (L 54090 26 58) true n54089 n54075.
Definition n54177 := Gate (L 54177 26 44) false n54082 n54083.
Definition n54168 := Gate (L 54168 93 143) false n54177 n54080.
Definition n54169 := Gate (L 54169 103 1129) true n54090 n54168.
Definition n54170 := Gate (L 54170 107 863) false n54169 n54097.
Definition n54171 := Gate (L 54171 93 144) false n54097 n54098.
Definition n54172 := Gate (L 54172 103 1130) false n54171 n54100.
Definition n54081 := Eq (L 54081 7 618) Function3 5.
Definition n54174 := Gate (L 54174 93 142) false n54173 n54081.
Definition n54175 := Gate (L 54175 103 1128) false n54174 n54083.
Definition n54176 := Gate (L 54176 107 862) true n54093 n54175.
Definition n54178 := Gate (L 54178 93 159) true n54093 n54177.
Definition n54179 := Gate (L 54179 26 45) false n54081 n54083.
Definition n54180 := Gate (L 54180 93 160) true n54093 n54179.
Definition n54084 := Eq (L 54084 7 621) Function7 0.
Definition n54095 := Gate (L 54095 26 46) true n54077 n54084.
Definition n54088 := Eq (L 54088 7 625) Function7 48.
Definition n54103 := Gate (L 54103 26 55) true n54077 n54088.
Definition n54096 := Gate (L 54096 93 147) true n54103 n54075.
Definition n54186 := Gate (L 54186 103 1133) false n54095 n54096.
Definition n54122 := Gate (L 54122 7 629) true (Input Alternate) (Input Immediate).
Definition n54123 := Gate (L 54123 93 150) false n54090 n54122.
Definition n54124 := Gate (L 54124 103 1142) false n54123 n54088.
Definition n54125 := Gate (L 54125 107 867) false n54124 n54085.
Definition n54126 := Gate (L 54126 26 54) true n54087 (Input Immediate).
Definition n54127 := Gate (L 54127 114 530) false n54125 n54126.
Definition n54128 := Gate (L 54128 26 51) true n54086 (Input Immediate).
Definition n54130 := Gate (L 54130 118 344) false n54127 n54128.
Definition n54131 := Gate (L 54131 121 338) false n54130 n54093.
Definition n54132 := Neg (L 54132 123 1032) n54131.
Definition n54133 := Gate (L 54133 129 483) true n54081 n54132.
Definition n54181 := Gate (L 54181 130 907) false n54186 n54133.
Definition n54105 := Gate (L 54105 26 56) false n54088 n54085.
Definition n54106 := Gate (L 54106 93 149) false n54105 n54087.
Definition n54107 := Gate (L 54107 103 1141) false n54106 n54086.
Definition n54108 := Neg (L 54108 107 866) n54107.
Definition n54109 := Gate (L 54109 114 529) true n54122 n54108.
Definition n54110 := Gate (L 54110 118 343) false n54090 n54109.
Definition n54111 := Gate (L 54111 121 337) true n54081 n54110.
Definition n54183 := Gate (L 54183 133 176) false n54181 n54111.
Definition n54112 := Gate (L 54112 26 57) true n54081 n54088.
Definition n54184 := Gate (L 54184 155 141) false n54183 n54112.
Definition n54137 := Gate (L 54137 7 612) true (Input WordForm) (Input Immediate).
Definition n54138 := Gate (L 54138 26 40) true n54137 n54077.
Definition n54140 := Gate (L 54140 93 140) true n54138 n54139.
Definition n54185 := Gate (L 54185 157 110) false n54184 n54140.
Definition n54187 := Gate (L 54187 107 864) false n54186 n54140.
Definition n54217 := Gate (L 54217 103 1134) false n54096 n54112.
Definition n54113 := Gate (L 54113 26 48) true n54081 n54085.
Definition n54188 := Gate (L 54188 93 164) true n54080 n54094.
Definition n54189 := Gate (L 54189 93 165) true n54083 n54094.
Definition n54104 := Gate (L 54104 93 148) true n54103 (Input Immediate).
Definition n54190 := Free (L 54190 7 633).
Definition n54191 := Gate (L 54191 103 1135) true n54104 n54190.
Definition n54192 := Free (L 54192 7 634).
Definition n54193 := Gate (L 54193 103 1136) true n54104 n54192.
Definition n54194 := Free (L 54194 7 635).
Definition n54195 := Gate (L 54195 103 1137) true n54104 n54194.
Definition n54196 := Free (L 54196 7 636).
Definition n54197 := Gate (L 54197 103 1138) true n54104 n54196.
Definition n54198 := Free (L 54198 7 637).
Definition n54199 := Gate (L 54199 103 1139) true n54104 n54198.
Definition n54114 := Gate (L 54114 26 53) true n54081 n54087.
Definition n54115 := Gate (L 54115 93 146) true n54114 (Input Immediate).
Definition n54116 := Free (L 54116 7 631).
Definition n54117 := Gate (L 54117 103 1132) true n54115 n54116.
Definition n54118 := Gate (L 54118 26 50) true n54081 n54086.
Definition n54119 := Gate (L 54119 93 145) true n54118 (Input Immediate).
Definition n54120 := Free (L 54120 7 632).
Definition n54121 := Gate (L 54121 103 1131) true n54119 n54120.
Definition n54102 := Gate (L 54102 26 61) true n54077 n54101.
Definition n54200 := Gate (L 54200 93 161) true n54078 n54093.
Definition n54201 := Gate (L 54201 93 162) true n54079 n54093.
Definition n54134 := Gate (L 54134 26 38) true (Input WordForm) n54075.
Definition n54135 := Gate (L 54135 93 138) true n54134 n54139.
Definition n54136 := Gate (L 54136 103 1125) true n54135 n54076.
Definition n54202 := Neg (L 54202 107 858) n54136.
Definition n54203 := Gate (L 54203 114 527) true (Input WordForm) n54202.
Definition n54219 := Neg (L 54219 103 1126) n54140.
Definition n54204 := Gate (L 54204 118 342) true n54203 n54219.
Definition n54205 := Gate (L 54205 26 41) false n54078 n54080.
Definition n54206 := Gate (L 54206 93 141) false n54205 n54082.
Definition n54207 := Gate (L 54207 103 1127) true n54092 n54206.
Definition n54208 := Neg (L 54208 107 861) n54207.
Definition n54209 := Gate (L 54209 121 336) true n54204 n54208.
Definition n54210 := Gate (L 54210 107 859) false n54136 n54140.
Definition n54212 := Gate (L 54212 93 156) true (Input WordForm) n54092.
Definition n54213 := Gate (L 54213 114 528) false n54210 n54212.
Definition n54214 := Gate (L 54214 130 908) true (Input WordForm) n54133.
Definition n54215 := Gate (L 54215 133 177) false n54213 n54214.
Definition n54216 := Gate (L 54216 123 1031) true (Input WordForm) n54111.
Definition n54218 := Gate (L 54218 107 865) true (Input WordForm) n54217.
Definition n54220 := Gate (L 54220 107 860) true (Input WordForm) n54219.
Definition n54221 := Gate (L 54221 103 1140) true (Input WordForm) n54104.
Definition circuit := Cone spec1 n54072 n54146 n54222
  (Join (Join (Join (Cell n54148) (Cell n54149)) (Join (Cell n54151) (Cell n54152))) (Join (Join (Join (Join (Join (Cell n54155) (Cell n54159)) (Join (Cell n54162) (Cell n54167))) (Join (Join (Cell n54170) (Cell n54172)) (Join (Cell n54176) (Cell n54178)))) (Join (Join (Join (Cell n54180) (Cell n54185)) (Join (Cell n54187) (Cell n54217))) (Join (Join (Cell n54111) (Cell n54113)) (Join (Cell n54188) (Cell n54189))))) (Join (Join (Join (Join (Cell n54191) (Cell n54193)) (Join (Cell n54195) (Cell n54197))) (Join (Join (Cell n54199) (Cell n54117)) (Join (Cell n54121) (Cell n54102)))) (Join (Join (Join (Cell n54200) (Cell n54201)) (Join (Cell n54209) (Cell n54215))) (Join (Join (Cell n54216) (Cell n54218)) (Join (Cell n54220) (Cell n54221))))))).
Lemma wiring : connected u1 (L 326604 118 345) circuit.
Proof.
  apply (ExAluDecoderCheck.connected_ok
    (List.repeat false 7 ++
     List.repeat true 1 ++
     List.repeat false 18 ++
     List.repeat true 2 ++
     List.repeat false 65 ++
     List.repeat true 1 ++
     List.repeat false 9 ++
     List.repeat true 1 ++
     List.repeat false 3 ++
     List.repeat true 1 ++
     List.repeat false 6 ++
     List.repeat true 1 ++
     List.repeat false 3 ++
     List.repeat true 1 ++
     List.repeat false 2 ++
     List.repeat true 1 ++
     List.repeat false 1 ++
     List.repeat true 1 ++
     List.repeat false 5 ++
     List.repeat true 2 ++
     List.repeat false 2 ++
     List.repeat true 1 ++
     List.repeat false 21 ++
     List.repeat true 1 ++
     List.repeat false 1 ++
     List.repeat true 1)).
  - intro f;destruct f;vm_compute;repeat constructor;discriminate.
  - vm_compute;reflexivity.
  - vm_compute;repeat constructor;discriminate.
Qed.
Lemma truth : table circuit.
Proof. intros st c; destruct c;vm_compute;repeat constructor. Qed.
Lemma decoded d st c : observed d st -> issued st u1 circuit c -> ExAluCore.controls st tree1 u1 c.
Proof.
  intros H I. exact (ExAluControl1.controls _ _ _ H (decode _ _ _ _ _ _ H wiring truth I)).
Qed.
End ExAluDecoder1.
