From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
From Huma Require Import HumaDutRdDecode HumaDutRdPlan HumaDutRdLookup HumaDutRdStep.
From Huma Require Import HumaDutUpper HumaDutUChain.
Import Upper.
From Huma Require Import HumaDutUData HumaDutSeqDecode HumaDutStatusBits.
From Huma Require Import HumaDutNpcNextField.
Import NpcNextField.
From Huma Require Import HumaDutUMux.
From Huma Require Import HumaDutNpcNextIndirect HumaDutUValue.
From Huma Require Import HumaDutBankRef HumaDutCsrNormalImmediate HumaDutStqWrite HumaDutCsrWrite.
Import NpcNextIndirect.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrPathTable HumaDutCsrNormalSkip HumaDutIrqPack HumaDutIrqBits HumaDutTrapLogic.

From Huma Require Import HumaDutRobDoneGrant HumaDutRobDoneLanes HumaDutRobDone HumaDutFenceNextSlot HumaDutNpcRob HumaDutRobDoneSpan HumaDutGrant HumaDutCsrNormalBuffer HumaDutCsrPathRoute.
From Huma Require Import HumaDutWbRobMask.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire HumaDutNpcDeepLifeWait.
From Huma Require Import HumaDutResultCheck.
Module CsrPathIqFault.
Import Result RobFlags RobPermit.
Definition rows:=[
(Faults (P 58202 218 279) (P 58203 222 259) (P 58204 247 149) (P 58205 218 280) (P 58206 250 227),(P 58201 267 623),(P 58208 268 54),(P 58209 268 458));
(Faults (P 58234 218 692) (P 58235 225 10) (P 58236 247 179) (P 58237 218 693) (P 58238 250 253),(P 58233 267 639),(P 58239 268 69),(P 58240 268 467));
(Faults (P 58266 219 76) (P 58268 228 10) (P 58269 247 202) (P 58270 219 77) (P 58271 250 270),(P 58265 267 647),(P 58272 268 76),(P 58273 268 471));
(Faults (P 58298 219 481) (P 58299 231 10) (P 58300 247 225) (P 58301 219 482) (P 58302 250 287),(P 58297 267 655),(P 58303 268 83),(P 58304 268 475));
(Faults (P 58330 219 888) (P 58331 234 10) (P 58332 247 248) (P 58333 219 889) (P 58334 250 304),(P 58329 267 663),(P 58335 268 90),(P 58336 268 479));
(Faults (P 58361 220 311) (P 58362 237 10) (P 58363 247 271) (P 58364 220 312) (P 58365 250 321),(P 58360 267 671),(P 58366 268 97),(P 58367 268 483));
(Faults (P 58393 220 722) (P 58394 240 10) (P 58395 247 294) (P 58396 220 723) (P 58397 250 338),(P 58392 267 679),(P 58398 268 104),(P 58399 268 487));
(Faults (P 58424 221 159) (P 58425 243 10) (P 58426 247 317) (P 58427 221 160) (P 58428 250 355),(P 58423 267 687),(P 58429 268 111),(P 58431 268 491));
(Faults (P 89890 218 295) (P 89891 222 266) (P 89892 247 156) (P 89893 218 296) (P 89894 250 235),(P 89874 267 630),(P 89875 268 60),(P 89876 268 463))].
Definition pins i := nth i rows (control,P 0 0 0,P 0 0 0,P 0 0 0).
Definition slot i:=if Nat.eqb i 8 then O else i.
Definition gate i:=if Nat.eqb i 8 then 89876 else flush (names i).
Definition wired j:=
 match pins j with (f,p,x,z) => let i:=slot j in
 ok i f /\ atw p 1 /\
 drives x 1 (VExprBinOp VBinBOr (refpin p) (refpin (fault f))) /\
 drives z 1 (VExprBinOp VBinBOr (refpin x) (RobFlags.field i 5)) /\ id z=gate j end.
Local Definition pages := Eval vm_compute in
 map (fun n=>existsb (Nat.eqb n)
 [218;219;220;221;222;225;228;231;234;237;240;243;247;250;267;268;269;279;286;287]%nat) (seq 0 288).
Local Definition checks m j :=
 match pins j with (f,p,x,z) => let i:=slot j in
 ResultCheck.drives_b m (a f) 1 (VExprBinOp VBinBOr (RobFlags.field i 15) (RobFlags.field i 14)) &&
 ResultCheck.drives_b m (b f) 1 (VExprBinOp VBinBOr (refpin (a f)) (RobFlags.field i 13)) &&
 ResultCheck.drives_b m (c f) 1 (VExprBinOp VBinBOr (refpin (b f)) (RobFlags.field i 12)) &&
 ResultCheck.drives_b m (kind9 f) 1 (test (tap_expr 5 (RobFlags.row i 0)) (RV.lit 5 9)) &&
 ResultCheck.drives_b m (fault f) 1 (VExprBinOp VBinBOr (refpin (c f)) (refpin (kind9 f))) &&
 ResultCheck.atw_b m p 1 &&
 ResultCheck.drives_b m x 1 (VExprBinOp VBinBOr (refpin p) (refpin (fault f))) &&
 ResultCheck.drives_b m z 1 (VExprBinOp VBinBOr (refpin x) (RobFlags.field i 5)) &&
 (id z =? gate j) end.
Local Lemma tested : let m:=ResultCheck.cache pages in
 forallb (checks m) (seq 0 9) && ResultCheck.atw_b m (P 58453 279 522) 1=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wires j:(j<9)%nat -> wired j.
Proof.
 intro I. pose proof (proj1 (andb_prop _ _ tested)) as E.
 rewrite forallb_forall in E. specialize (E j (proj2 (in_seq 9 0 j) ltac:(lia))).
 unfold wired,checks in *. destruct (pins j) as [[[f p] x] z].
 repeat rewrite andb_true_iff in E. destruct E as ((((((((A&B)&C)&D)&F)&G)&J)&K)&L).
 exact (conj (conj (ResultCheck.drives_ok _ _ _ _ A)
   (conj (ResultCheck.drives_ok _ _ _ _ B) (conj (ResultCheck.drives_ok _ _ _ _ C)
   (conj (ResultCheck.drives_ok _ _ _ _ D) (ResultCheck.drives_ok _ _ _ _ F)))))
   (conj (ResultCheck.atw_ok _ _ _ G)
    (conj (ResultCheck.drives_ok _ _ _ _ J)
      (conj (ResultCheck.drives_ok _ _ _ _ K) (proj1 (Z.eqb_eq _ _) L))))).
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma mark j : (j<9)%nat -> RobFlags.exceptions st (slot j)=true -> PhysicalGuard.read d st (gate j) true.
Proof.
 intros J F. pose proof (wires j J) as X. unfold wired in X.
 destruct (pins j) as [[[f p] x] z]. destruct X as (A&B&C&D&E).
 assert (I:(slot j<8)%nat) by (unfold slot;destruct (Nat.eqb_spec j 8);lia).
 pose proof (RobFlags.fault_logic _ _ H _ _ I A) as U. rewrite F in U.
 pose proof (RobFlags.either d st H x _ _ (flag st (id p)) true C (tap_bit d st H _ _ _ B) U) as K.
 rewrite orb_true_r in K. rewrite <-E.
 exact (RobFlags.either d st H z _ _ true _ D K (RobFlags.field_at _ _ H (slot j) 5 I ltac:(lia))).
Qed.
Lemma ordinary h : (h<8)%nat -> EdgeRetire.rob_valid st h=1 -> RobDone.single st=false ->
 RobFlags.exceptions st h=false.
Proof.
 intros I E S. unfold EdgeRetire.rob_valid in E. unfold RobDone.single in S.
 rewrite (RobGrant.single_mask _ _ H),S in E.
 assert (T:Z.testbit (word st 58582) (Z.of_nat h)=true) by (rewrite <-Reclaim.extract,E by lia;reflexivity).
 pose proof (proj2 (proj1 (proj1 (proj2 (RobDone.prefix_bit _ _ H h I T) h (Nat.le_refl h))))) as G.
 destruct (RobFlags.exceptions st h) eqn:F;[|reflexivity].
 pose proof (mark h ltac:(lia)) as K. unfold slot,gate in K.
 rewrite (proj2 (Nat.eqb_neq h 8) ltac:(lia)) in K.
 rewrite (ReadRoute.bit_value _ _ _ _ (K F)) in G. discriminate.
Qed.
Lemma alone : RobDone.single st=true -> RobSpan.count st=1%nat.
Proof. intro S. unfold RobDone.single in S. unfold RobSpan.count. rewrite (RobGrant.single_mask _ _ H),S. reflexivity. Qed.
Lemma clean h: (h<RobSpan.count st)%nat -> flag st 89879=false \/ (S h<RobSpan.count st)%nat ->
 CsrIrq.taken st=false /\ RobFlags.exceptions st h=false.
Proof.
 intros V W. destruct (RobDone.single st) eqn:R.
 - rewrite (alone R) in W,V. replace h with O in * by lia. destruct W as [F|F];[|lia].
   split;[exact (NpcDeepLifeWait.no_irq _ _ H F)|].
   destruct (RobFlags.exceptions st 0) eqn:K;[|reflexivity].
   assert (Y:PhysicalGuard.read d st 89876 true) by exact (mark 8 ltac:(lia) K).
   pose proof (proj1 (CsrIrq.actual _ _ H)) as G.
   pose proof (CsrIrq.lor d st H 58454 286 41 58447 58453 _ _ ltac:(vm_compute;reflexivity) G
    (tap_bit _ _ H 58453 279 522 (ResultCheck.atw_ok _ _ _ (proj2 (andb_prop _ _ tested))))) as Q.
   unfold RobDone.single in R. rewrite R in Q.
   pose proof (CsrIrq.lor d st H 89878 269 585 89876 58447 _ _ ltac:(vm_compute;reflexivity) Y G) as X.
   pose proof (CsrIrq.land d st H 89879 287 110 58454 89878 _ _ ltac:(vm_compute;reflexivity) Q X) as Z.
   rewrite (ReadRoute.bit_value _ _ _ _ Z) in F. discriminate.
 - destruct (RobSpan.spec d st H) as [B Q]. split.
   + exact (proj1 (proj1 (orb_false_iff _ _) R)).
   + exact (ordinary h ltac:(lia) (proj2 (Q h) V) R).
Qed.
End Run.
End CsrPathIqFault.
