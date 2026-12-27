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
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutExLoadPort HumaStore.
From Huma Require Import HumaDutPipelineLoadExtract HumaDutPtwNextQuery HumaDutExLoadResponse HumaDutRobFlags.
From Huma Require Import HumaDutPipelineLoadExtend HumaDutPipelineWriteParkPins HumaDutNpcBankCheck HumaDutLoadHistory.
From Huma Require Import HumaDutPipelineLoadShifted.
From Huma Require Import HumaDutPipelineLoadExpandPins.
From Huma Require Import HumaDutPipelineLoadExpand HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutPipelineWriteIndex HumaDutPipelineLoadRawPins HumaDutStqPack.
From Huma Require Import HumaDutResultCheck.
Module PipelineLoadCachePins.
Import ExLoadPort PipelineLoadShifted PipelineLoadExpandPins.
Definition bank i:=match i with
 | 14%nat=>Port (L 193206 120 142) (L 94275 122 707) (L 94276 125 252) (L 94277 126 0) (L 94278 130 75) (L 94279 132 164) (L 362270 0 108) (L 362271 0 109)
 | 15%nat=>Port (L 193212 120 146) (L 94300 122 777) (L 94301 126 1) (L 94302 127 0) (L 94303 130 76) (L 94304 132 165) (L 362272 0 110) (L 362273 0 111)
 | 16%nat=>Port (L 193219 120 150) (L 94326 122 847) (L 94327 127 1) (L 94328 128 0) (L 94329 130 77) (L 94330 132 166) (L 362274 0 112) (L 362275 0 113)
 | _=>Port (L 177376 133 799) (L 94351 156 506) (L 94352 158 216) (L 94353 159 0) (L 94354 160 571) (L 94355 161 610) (L 362276 0 114) (L 362277 0 115) end.
Definition invert e:=VExprUniOp VUniNeg (RV.resize 7 (join 7 6 (RV.lit 1 0) e)).
Definition code c:=t (addr c) 32 0.
Definition wired i:=
 let c:=bank i in let p:=cache i in
 meta p=outer c /\ width p=185 /\ off p=135 /\ addr c=snd (PipelineWriteIndex.route i) /\
 proper 6 (code c) /\ drives (index7 c) 7 (invert (tap_expr 6 (code c))) /\
 drives (allowed c) 1 (legal_index (id (index7 c))) /\
 drives (shifted c) 185 (ExLoadArray.port (id (index7 c))) /\
 drives (inner c) 185 (VExprCond (op (allowed c)) (op (shifted c)) (op (fill1 c))) /\
 drives (outer c) 185 (VExprCond (ExLoadPort.high (id (index7 c))) (op (inner c)) (op (fill2 c))) /\
 filler (fill1 c) /\ filler (fill2 c) /\
 drives (arg p) 32 (VExprBinOp VBinShr (op (PipelineLoadRawPins.port i))
    (join 5 3 (tap_expr 2 (t (meta p) 185 70)) (RV.lit 3 0))).
Definition pages:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n)
  [126;127;128;159]%nat) (seq 0 857).
Lemma table:let f:=ResultCheck.cache pages in forallb (fun i=>let c:=bank i in
 NpcBankCheck.drive f (shifted c) 185 (ExLoadArray.port (id (index7 c)))) (seq 14 4)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma cert i:(14<=i<18)%nat -> wired i.
Proof.
 intro I. pose proof table as Y. cbv zeta in Y.
 pose proof (NpcBankCheck.drive_ok _ _ _ _ (proj1 (forallb_forall _ _) Y i ltac:(apply in_seq;lia))) as X.
 unfold wired. cbv zeta. let Z:=match goal with |- ?A /\ ?B /\ ?C /\ ?D /\ ?E /\ ?F /\ ?G /\ ?W /\ ?R => constr:(A /\ B /\ C /\ D /\ E /\ F /\ G /\ R) end in
 enough (T:Z) by (destruct T as (A&B&C&D&E&F&G&R);exact (conj A (conj B (conj C (conj D (conj E (conj F (conj G (conj X R))))))))).
 all:clear X Y. all:revert I. all:intro I. all:assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 all:destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate.
Qed.
End PipelineLoadCachePins.
