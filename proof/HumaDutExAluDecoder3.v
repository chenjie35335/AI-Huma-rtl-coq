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
From Huma Require Import HumaDutExAluDecodeBus HumaDutExAluCore HumaDutExAluRows3
  HumaDutExAluUnit3 HumaDutExAluControl3.
From Huma Require Import HumaDutExAluDecoderCheck.
Module ExAluDecoder3.
Import ExAluDecode ExAluDecodeBus.
Definition spec3 := Spec (L 236859 849 887) (L 236860 849 888) (L 236865 849 893) (L 236863 849 891) (L 236872 849 900).
Definition n55061 := Eq (L 55061 7 713) Uop 1.
Definition n55064 := Eq (L 55064 7 687) Function3 0.
Definition n55067 := Eq (L 55067 7 689) Function3 2.
Definition n55080 := Eq (L 55080 7 701) Function7 16.
Definition n55063 := Neg (L 55063 7 685) (Input Immediate).
Definition n55081 := Gate (L 55081 28 57) true n55080 n55063.
Definition n55130 := Gate (L 55130 93 221) true n55067 n55081.
Definition n55131 := Gate (L 55131 103 1199) false n55064 n55130.
Definition n55069 := Eq (L 55069 7 691) Function3 4.
Definition n55132 := Gate (L 55132 93 222) true n55069 n55081.
Definition n55133 := Gate (L 55133 107 901) false n55131 n55132.
Definition n55071 := Eq (L 55071 7 693) Function3 6.
Definition n55134 := Gate (L 55134 93 223) true n55071 n55081.
Definition n55135 := Gate (L 55135 114 550) false n55133 n55134.
Definition n55062 := Eq (L 55062 7 714) Uop 16.
Definition n55211 := Neg (L 55211 29 32) n55062.
Definition n55136 := Gate (L 55136 28 37) true n55064 (Input Alternate).
Definition n55137 := Gate (L 55137 93 209) true n55136 n55063.
Definition n55162 := Gate (L 55162 28 41) false n55069 n55071.
Definition n55138 := Gate (L 55138 93 224) true n55081 n55162.
Definition n55139 := Gate (L 55139 28 40) false n55067 n55071.
Definition n55140 := Gate (L 55140 93 225) true n55081 n55139.
Definition n55089 := Eq (L 55089 7 702) Function7 5.
Definition n55082 := Gate (L 55082 28 58) true n55089 n55063.
Definition n55152 := Gate (L 55152 93 228) false n55081 n55082.
Definition n55149 := Neg (L 55149 103 1201) n55152.
Definition n55141 := Gate (L 55141 107 902) true n55067 n55149.
Definition n55068 := Eq (L 55068 7 690) Function3 3.
Definition n55142 := Neg (L 55142 93 227) n55082.
Definition n55143 := Gate (L 55143 103 1200) true n55068 n55142.
Definition n55072 := Eq (L 55072 7 694) Function3 7.
Definition n55128 := Eq (L 55128 7 704) Function7 4.
Definition n55083 := Gate (L 55083 28 60) true n55128 n55063.
Definition n55144 := Gate (L 55144 93 233) false n55082 n55083.
Definition n55145 := Neg (L 55145 103 1203) n55144.
Definition n55146 := Gate (L 55146 107 905) true n55072 n55145.
Definition n55065 := Eq (L 55065 7 688) Function3 1.
Definition n55074 := Eq (L 55074 7 696) Function7 36.
Definition n55086 := Gate (L 55086 28 45) true n55065 n55074.
Definition n55148 := Gate (L 55148 114 553) false n55146 n55086.
Definition n55150 := Gate (L 55150 107 903) true n55071 n55149.
Definition n55075 := Eq (L 55075 7 697) Function7 20.
Definition n55087 := Gate (L 55087 28 47) true n55065 n55075.
Definition n55151 := Gate (L 55151 114 551) false n55150 n55087.
Definition n55153 := Gate (L 55153 103 1202) false n55152 n55083.
Definition n55154 := Neg (L 55154 107 904) n55153.
Definition n55155 := Gate (L 55155 114 552) true n55069 n55154.
Definition n55076 := Eq (L 55076 7 698) Function7 52.
Definition n55088 := Gate (L 55088 28 50) true n55065 n55076.
Definition n55156 := Gate (L 55156 118 359) false n55155 n55088.
Definition n55078 := Eq (L 55078 7 700) Function7 32.
Definition n55079 := Gate (L 55079 28 56) true n55078 n55063.
Definition n55166 := Gate (L 55166 28 42) false n55071 n55072.
Definition n55157 := Gate (L 55157 93 213) false n55166 n55069.
Definition n55158 := Gate (L 55158 103 1185) true n55079 n55157.
Definition n55159 := Gate (L 55159 107 896) false n55158 n55086.
Definition n55160 := Gate (L 55160 93 214) false n55086 n55087.
Definition n55161 := Gate (L 55161 103 1186) false n55160 n55088.
Definition n55070 := Eq (L 55070 7 692) Function3 5.
Definition n55163 := Gate (L 55163 93 212) false n55162 n55070.
Definition n55164 := Gate (L 55164 103 1184) false n55163 n55072.
Definition n55165 := Gate (L 55165 107 895) true n55082 n55164.
Definition n55167 := Gate (L 55167 93 229) true n55082 n55166.
Definition n55168 := Gate (L 55168 28 43) false n55070 n55072.
Definition n55169 := Gate (L 55169 93 230) true n55082 n55168.
Definition n55073 := Eq (L 55073 7 695) Function7 0.
Definition n55084 := Gate (L 55084 28 44) true n55065 n55073.
Definition n55077 := Eq (L 55077 7 699) Function7 48.
Definition n55091 := Gate (L 55091 28 53) true n55065 n55077.
Definition n55085 := Gate (L 55085 93 217) true n55091 n55063.
Definition n55174 := Gate (L 55174 103 1189) false n55084 n55085.
Definition n55111 := Gate (L 55111 7 703) true (Input Alternate) (Input Immediate).
Definition n55112 := Gate (L 55112 93 220) false n55079 n55111.
Definition n55113 := Gate (L 55113 103 1198) false n55112 n55077.
Definition n55114 := Gate (L 55114 107 900) false n55113 n55074.
Definition n55115 := Gate (L 55115 28 52) true n55076 (Input Immediate).
Definition n55116 := Gate (L 55116 114 549) false n55114 n55115.
Definition n55117 := Gate (L 55117 28 49) true n55075 (Input Immediate).
Definition n55118 := Gate (L 55118 118 357) false n55116 n55117.
Definition n55119 := Gate (L 55119 121 346) false n55118 n55082.
Definition n55120 := Neg (L 55120 123 1038) n55119.
Definition n55121 := Gate (L 55121 129 487) true n55070 n55120.
Definition n55170 := Gate (L 55170 130 913) false n55174 n55121.
Definition n55094 := Gate (L 55094 28 54) false n55077 n55074.
Definition n55095 := Gate (L 55095 93 219) false n55094 n55076.
Definition n55096 := Gate (L 55096 103 1197) false n55095 n55075.
Definition n55097 := Neg (L 55097 107 899) n55096.
Definition n55098 := Gate (L 55098 114 548) true n55111 n55097.
Definition n55099 := Gate (L 55099 118 356) false n55079 n55098.
Definition n55100 := Gate (L 55100 121 345) true n55070 n55099.
Definition n55171 := Gate (L 55171 133 182) false n55170 n55100.
Definition n55101 := Gate (L 55101 28 55) true n55070 n55077.
Definition n55172 := Gate (L 55172 155 145) false n55171 n55101.
Definition n55126 := Gate (L 55126 7 686) true (Input WordForm) (Input Immediate).
Definition n55127 := Gate (L 55127 28 38) true n55126 n55065.
Definition n55129 := Gate (L 55129 93 210) true n55127 n55128.
Definition n55173 := Gate (L 55173 157 114) false n55172 n55129.
Definition n55176 := Gate (L 55176 107 897) false n55174 n55129.
Definition n55206 := Gate (L 55206 103 1190) false n55085 n55101.
Definition n55102 := Gate (L 55102 28 46) true n55070 n55074.
Definition n55177 := Gate (L 55177 93 234) true n55069 n55083.
Definition n55178 := Gate (L 55178 93 235) true n55072 n55083.
Definition n55093 := Gate (L 55093 93 218) true n55091 (Input Immediate).
Definition n55179 := Free (L 55179 7 707).
Definition n55180 := Gate (L 55180 103 1191) true n55093 n55179.
Definition n55181 := Free (L 55181 7 708).
Definition n55182 := Gate (L 55182 103 1192) true n55093 n55181.
Definition n55183 := Free (L 55183 7 709).
Definition n55184 := Gate (L 55184 103 1193) true n55093 n55183.
Definition n55185 := Free (L 55185 7 710).
Definition n55186 := Gate (L 55186 103 1194) true n55093 n55185.
Definition n55187 := Free (L 55187 7 711).
Definition n55188 := Gate (L 55188 103 1195) true n55093 n55187.
Definition n55103 := Gate (L 55103 28 51) true n55070 n55076.
Definition n55104 := Gate (L 55104 93 216) true n55103 (Input Immediate).
Definition n55105 := Free (L 55105 7 705).
Definition n55106 := Gate (L 55106 103 1188) true n55104 n55105.
Definition n55107 := Gate (L 55107 28 48) true n55070 n55075.
Definition n55108 := Gate (L 55108 93 215) true n55107 (Input Immediate).
Definition n55109 := Free (L 55109 7 706).
Definition n55110 := Gate (L 55110 103 1187) true n55108 n55109.
Definition n55090 := Gate (L 55090 28 59) true n55065 n55089.
Definition n55189 := Gate (L 55189 93 231) true n55067 n55082.
Definition n55190 := Gate (L 55190 93 232) true n55068 n55082.
Definition n55123 := Gate (L 55123 28 36) true (Input WordForm) n55063.
Definition n55124 := Gate (L 55124 93 208) true n55123 n55128.
Definition n55125 := Gate (L 55125 103 1181) true n55124 n55064.
Definition n55191 := Neg (L 55191 107 891) n55125.
Definition n55192 := Gate (L 55192 114 546) true (Input WordForm) n55191.
Definition n55208 := Neg (L 55208 103 1182) n55129.
Definition n55193 := Gate (L 55193 118 355) true n55192 n55208.
Definition n55194 := Gate (L 55194 28 39) false n55067 n55069.
Definition n55195 := Gate (L 55195 93 211) false n55194 n55071.
Definition n55196 := Gate (L 55196 103 1183) true n55081 n55195.
Definition n55197 := Neg (L 55197 107 894) n55196.
Definition n55198 := Gate (L 55198 121 344) true n55193 n55197.
Definition n55199 := Gate (L 55199 107 892) false n55125 n55129.
Definition n55200 := Gate (L 55200 93 226) true (Input WordForm) n55081.
Definition n55201 := Gate (L 55201 114 547) false n55199 n55200.
Definition n55202 := Gate (L 55202 130 914) true (Input WordForm) n55121.
Definition n55203 := Gate (L 55203 133 183) false n55201 n55202.
Definition n55205 := Gate (L 55205 123 1037) true (Input WordForm) n55100.
Definition n55207 := Gate (L 55207 107 898) true (Input WordForm) n55206.
Definition n55209 := Gate (L 55209 107 893) true (Input WordForm) n55208.
Definition n55210 := Gate (L 55210 103 1196) true (Input WordForm) n55093.
Definition circuit := Cone spec3 n55061 n55135 n55211
  (Join (Join (Join (Cell n55137) (Cell n55138)) (Join (Cell n55140) (Cell n55141))) (Join (Join (Join (Join (Join (Cell n55143) (Cell n55148)) (Join (Cell n55151) (Cell n55156))) (Join (Join (Cell n55159) (Cell n55161)) (Join (Cell n55165) (Cell n55167)))) (Join (Join (Join (Cell n55169) (Cell n55173)) (Join (Cell n55176) (Cell n55206))) (Join (Join (Cell n55100) (Cell n55102)) (Join (Cell n55177) (Cell n55178))))) (Join (Join (Join (Join (Cell n55180) (Cell n55182)) (Join (Cell n55184) (Cell n55186))) (Join (Join (Cell n55188) (Cell n55106)) (Join (Cell n55110) (Cell n55090)))) (Join (Join (Join (Cell n55189) (Cell n55190)) (Join (Cell n55198) (Cell n55203))) (Join (Join (Cell n55205) (Cell n55207)) (Join (Cell n55209) (Cell n55210))))))).
Lemma wiring : connected u3 (L 325840 118 358) circuit.
Proof.
  apply (ExAluDecoderCheck.connected_ok
    (List.repeat false 7 ++
     List.repeat true 1 ++
     List.repeat false 20 ++
     List.repeat true 2 ++
     List.repeat false 63 ++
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
Lemma decoded d st c : observed d st -> issued st u3 circuit c -> ExAluCore.controls st tree3 u3 c.
Proof.
  intros H I. exact (ExAluControl3.controls _ _ _ H (decode _ _ _ _ _ _ H wiring truth I)).
Qed.
End ExAluDecoder3.
