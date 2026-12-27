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
From Huma Require Import HumaDutExAluDecodeBus HumaDutExAluCore HumaDutExAluRows5
  HumaDutExAluUnit5 HumaDutExAluControl5.
From Huma Require Import HumaDutExAluDecoderCheck.
Module ExAluDecoder5.
Import ExAluDecode ExAluDecodeBus.
Definition spec5 := Spec (L 236279 849 307) (L 236280 849 308) (L 236285 849 313) (L 236283 849 311) (L 236292 849 320).
Definition n56038 := Eq (L 56038 7 775) Uop 1.
Definition n56041 := Eq (L 56041 7 749) Function3 0.
Definition n56043 := Eq (L 56043 7 751) Function3 2.
Definition n56056 := Eq (L 56056 7 763) Function7 16.
Definition n56040 := Neg (L 56040 7 747) (Input Immediate).
Definition n56058 := Gate (L 56058 30 54) true n56056 n56040.
Definition n56106 := Gate (L 56106 93 285) true n56043 n56058.
Definition n56107 := Gate (L 56107 103 1251) false n56041 n56106.
Definition n56045 := Eq (L 56045 7 753) Function3 4.
Definition n56108 := Gate (L 56108 93 286) true n56045 n56058.
Definition n56109 := Gate (L 56109 107 933) false n56107 n56108.
Definition n56047 := Eq (L 56047 7 755) Function3 6.
Definition n56111 := Gate (L 56111 93 287) true n56047 n56058.
Definition n56112 := Gate (L 56112 114 568) false n56109 n56111.
Definition n56039 := Eq (L 56039 7 776) Uop 16.
Definition n56188 := Neg (L 56188 31 32) n56039.
Definition n56113 := Gate (L 56113 30 34) true n56041 (Input Alternate).
Definition n56114 := Gate (L 56114 93 273) true n56113 n56040.
Definition n56140 := Gate (L 56140 30 38) false n56045 n56047.
Definition n56115 := Gate (L 56115 93 288) true n56058 n56140.
Definition n56116 := Gate (L 56116 30 37) false n56043 n56047.
Definition n56117 := Gate (L 56117 93 289) true n56058 n56116.
Definition n56066 := Eq (L 56066 7 764) Function7 5.
Definition n56059 := Gate (L 56059 30 55) true n56066 n56040.
Definition n56129 := Gate (L 56129 93 292) false n56058 n56059.
Definition n56125 := Neg (L 56125 103 1253) n56129.
Definition n56118 := Gate (L 56118 107 934) true n56043 n56125.
Definition n56044 := Eq (L 56044 7 752) Function3 3.
Definition n56119 := Neg (L 56119 93 291) n56059.
Definition n56120 := Gate (L 56120 103 1252) true n56044 n56119.
Definition n56048 := Eq (L 56048 7 756) Function3 7.
Definition n56104 := Eq (L 56104 7 766) Function7 4.
Definition n56060 := Gate (L 56060 30 57) true n56104 n56040.
Definition n56121 := Gate (L 56121 93 297) false n56059 n56060.
Definition n56122 := Neg (L 56122 103 1255) n56121.
Definition n56123 := Gate (L 56123 107 937) true n56048 n56122.
Definition n56042 := Eq (L 56042 7 750) Function3 1.
Definition n56050 := Eq (L 56050 7 758) Function7 36.
Definition n56063 := Gate (L 56063 30 42) true n56042 n56050.
Definition n56124 := Gate (L 56124 114 571) false n56123 n56063.
Definition n56126 := Gate (L 56126 107 935) true n56047 n56125.
Definition n56051 := Eq (L 56051 7 759) Function7 20.
Definition n56064 := Gate (L 56064 30 44) true n56042 n56051.
Definition n56128 := Gate (L 56128 114 569) false n56126 n56064.
Definition n56130 := Gate (L 56130 103 1254) false n56129 n56060.
Definition n56131 := Neg (L 56131 107 936) n56130.
Definition n56132 := Gate (L 56132 114 570) true n56045 n56131.
Definition n56052 := Eq (L 56052 7 760) Function7 52.
Definition n56065 := Gate (L 56065 30 47) true n56042 n56052.
Definition n56133 := Gate (L 56133 118 371) false n56132 n56065.
Definition n56054 := Eq (L 56054 7 762) Function7 32.
Definition n56055 := Gate (L 56055 30 53) true n56054 n56040.
Definition n56144 := Gate (L 56144 30 39) false n56047 n56048.
Definition n56134 := Gate (L 56134 93 277) false n56144 n56045.
Definition n56135 := Gate (L 56135 103 1237) true n56055 n56134.
Definition n56136 := Gate (L 56136 107 928) false n56135 n56063.
Definition n56138 := Gate (L 56138 93 278) false n56063 n56064.
Definition n56139 := Gate (L 56139 103 1238) false n56138 n56065.
Definition n56046 := Eq (L 56046 7 754) Function3 5.
Definition n56141 := Gate (L 56141 93 276) false n56140 n56046.
Definition n56142 := Gate (L 56142 103 1236) false n56141 n56048.
Definition n56143 := Gate (L 56143 107 927) true n56059 n56142.
Definition n56145 := Gate (L 56145 93 293) true n56059 n56144.
Definition n56146 := Gate (L 56146 30 40) false n56046 n56048.
Definition n56147 := Gate (L 56147 93 294) true n56059 n56146.
Definition n56049 := Eq (L 56049 7 757) Function7 0.
Definition n56061 := Gate (L 56061 30 41) true n56042 n56049.
Definition n56053 := Eq (L 56053 7 761) Function7 48.
Definition n56068 := Gate (L 56068 30 50) true n56042 n56053.
Definition n56062 := Gate (L 56062 93 281) true n56068 n56040.
Definition n56152 := Gate (L 56152 103 1241) false n56061 n56062.
Definition n56088 := Gate (L 56088 7 765) true (Input Alternate) (Input Immediate).
Definition n56089 := Gate (L 56089 93 284) false n56055 n56088.
Definition n56090 := Gate (L 56090 103 1250) false n56089 n56053.
Definition n56091 := Gate (L 56091 107 932) false n56090 n56050.
Definition n56092 := Gate (L 56092 30 49) true n56052 (Input Immediate).
Definition n56093 := Gate (L 56093 114 567) false n56091 n56092.
Definition n56094 := Gate (L 56094 30 46) true n56051 (Input Immediate).
Definition n56095 := Gate (L 56095 118 369) false n56093 n56094.
Definition n56096 := Gate (L 56096 121 354) false n56095 n56059.
Definition n56097 := Neg (L 56097 123 1044) n56096.
Definition n56098 := Gate (L 56098 129 491) true n56046 n56097.
Definition n56148 := Gate (L 56148 130 919) false n56152 n56098.
Definition n56070 := Gate (L 56070 30 51) false n56053 n56050.
Definition n56071 := Gate (L 56071 93 283) false n56070 n56052.
Definition n56072 := Gate (L 56072 103 1249) false n56071 n56051.
Definition n56073 := Neg (L 56073 107 931) n56072.
Definition n56074 := Gate (L 56074 114 566) true n56088 n56073.
Definition n56075 := Gate (L 56075 118 368) false n56055 n56074.
Definition n56076 := Gate (L 56076 121 353) true n56046 n56075.
Definition n56149 := Gate (L 56149 133 188) false n56148 n56076.
Definition n56077 := Gate (L 56077 30 52) true n56046 n56053.
Definition n56150 := Gate (L 56150 155 149) false n56149 n56077.
Definition n56102 := Gate (L 56102 7 748) true (Input WordForm) (Input Immediate).
Definition n56103 := Gate (L 56103 30 35) true n56102 n56042.
Definition n56105 := Gate (L 56105 93 274) true n56103 n56104.
Definition n56151 := Gate (L 56151 157 118) false n56150 n56105.
Definition n56153 := Gate (L 56153 107 929) false n56152 n56105.
Definition n56183 := Gate (L 56183 103 1242) false n56062 n56077.
Definition n56078 := Gate (L 56078 30 43) true n56046 n56050.
Definition n56154 := Gate (L 56154 93 298) true n56045 n56060.
Definition n56155 := Gate (L 56155 93 299) true n56048 n56060.
Definition n56069 := Gate (L 56069 93 282) true n56068 (Input Immediate).
Definition n56156 := Free (L 56156 7 769).
Definition n56157 := Gate (L 56157 103 1243) true n56069 n56156.
Definition n56158 := Free (L 56158 7 770).
Definition n56159 := Gate (L 56159 103 1244) true n56069 n56158.
Definition n56160 := Free (L 56160 7 771).
Definition n56161 := Gate (L 56161 103 1245) true n56069 n56160.
Definition n56162 := Free (L 56162 7 772).
Definition n56163 := Gate (L 56163 103 1246) true n56069 n56162.
Definition n56164 := Free (L 56164 7 773).
Definition n56165 := Gate (L 56165 103 1247) true n56069 n56164.
Definition n56079 := Gate (L 56079 30 48) true n56046 n56052.
Definition n56080 := Gate (L 56080 93 280) true n56079 (Input Immediate).
Definition n56081 := Free (L 56081 7 767).
Definition n56083 := Gate (L 56083 103 1240) true n56080 n56081.
Definition n56084 := Gate (L 56084 30 45) true n56046 n56051.
Definition n56085 := Gate (L 56085 93 279) true n56084 (Input Immediate).
Definition n56086 := Free (L 56086 7 768).
Definition n56087 := Gate (L 56087 103 1239) true n56085 n56086.
Definition n56067 := Gate (L 56067 30 56) true n56042 n56066.
Definition n56167 := Gate (L 56167 93 295) true n56043 n56059.
Definition n56168 := Gate (L 56168 93 296) true n56044 n56059.
Definition n56099 := Gate (L 56099 30 33) true (Input WordForm) n56040.
Definition n56100 := Gate (L 56100 93 272) true n56099 n56104.
Definition n56101 := Gate (L 56101 103 1233) true n56100 n56041.
Definition n56169 := Neg (L 56169 107 923) n56101.
Definition n56170 := Gate (L 56170 114 564) true (Input WordForm) n56169.
Definition n56185 := Neg (L 56185 103 1234) n56105.
Definition n56171 := Gate (L 56171 118 367) true n56170 n56185.
Definition n56172 := Gate (L 56172 30 36) false n56043 n56045.
Definition n56173 := Gate (L 56173 93 275) false n56172 n56047.
Definition n56174 := Gate (L 56174 103 1235) true n56058 n56173.
Definition n56175 := Neg (L 56175 107 926) n56174.
Definition n56176 := Gate (L 56176 121 352) true n56171 n56175.
Definition n56177 := Gate (L 56177 107 924) false n56101 n56105.
Definition n56178 := Gate (L 56178 93 290) true (Input WordForm) n56058.
Definition n56179 := Gate (L 56179 114 565) false n56177 n56178.
Definition n56180 := Gate (L 56180 130 920) true (Input WordForm) n56098.
Definition n56181 := Gate (L 56181 133 189) false n56179 n56180.
Definition n56182 := Gate (L 56182 123 1043) true (Input WordForm) n56076.
Definition n56184 := Gate (L 56184 107 930) true (Input WordForm) n56183.
Definition n56186 := Gate (L 56186 107 925) true (Input WordForm) n56185.
Definition n56187 := Gate (L 56187 103 1248) true (Input WordForm) n56069.
Definition circuit := Cone spec5 n56038 n56112 n56188
  (Join (Join (Join (Cell n56114) (Cell n56115)) (Join (Cell n56117) (Cell n56118))) (Join (Join (Join (Join (Join (Cell n56120) (Cell n56124)) (Join (Cell n56128) (Cell n56133))) (Join (Join (Cell n56136) (Cell n56139)) (Join (Cell n56143) (Cell n56145)))) (Join (Join (Join (Cell n56147) (Cell n56151)) (Join (Cell n56153) (Cell n56183))) (Join (Join (Cell n56076) (Cell n56078)) (Join (Cell n56154) (Cell n56155))))) (Join (Join (Join (Join (Cell n56157) (Cell n56159)) (Join (Cell n56161) (Cell n56163))) (Join (Join (Cell n56165) (Cell n56083)) (Join (Cell n56087) (Cell n56067)))) (Join (Join (Join (Cell n56167) (Cell n56168)) (Join (Cell n56176) (Cell n56181))) (Join (Join (Cell n56182) (Cell n56184)) (Join (Cell n56186) (Cell n56187))))))).
Lemma wiring : connected u5 (L 325057 118 370) circuit.
Proof.
  apply (ExAluDecoderCheck.connected_ok
    (List.repeat false 7 ++
     List.repeat true 1 ++
     List.repeat false 22 ++
     List.repeat true 2 ++
     List.repeat false 61 ++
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
Lemma decoded d st c : observed d st -> issued st u5 circuit c -> ExAluCore.controls st tree5 u5 c.
Proof.
  intros H I. exact (ExAluControl5.controls _ _ _ H (decode _ _ _ _ _ _ H wiring truth I)).
Qed.
End ExAluDecoder5.
