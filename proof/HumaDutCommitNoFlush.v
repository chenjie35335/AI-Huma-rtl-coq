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
From Huma Require Import HumaDutSqNextGeneration HumaDutRobDonePhysical.
From Huma Require Import HumaDutResultCheck.
Module CommitNoFlush.
Import Result RobFlags RobPermit.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma signal i k n v m : (i<8)%nat ->
 located 268 m v 1 ->
 drives (P k 268 n) 1 (VExprBinOp VBinBOr (node v) (RobFlags.field i 5)) ->
 RobFlags.on st i 5=true -> PhysicalGuard.read d st k true.
Proof.
 intros I T D B.
 pose proof (RobFlags.field_at d st H i 5 I ltac:(lia)) as J. rewrite B in J.
 pose proof (RobFlags.either d st H (P k 268 n) (node v) (RobFlags.field i 5)
   (flag st v) true D (tap_bit d st H v 268 m T) J) as X.
 now rewrite orb_true_r in X.
Qed.

Local Definition lane i := nth i [
  (P 58209 268 458,P 58208 268 54);
  (P 58240 268 467,P 58239 268 69);
  (P 58273 268 471,P 58272 268 76);
  (P 58304 268 475,P 58303 268 83);
  (P 58336 268 479,P 58335 268 90);
  (P 58367 268 483,P 58366 268 97);
  (P 58399 268 487,P 58398 268 104);
  (P 58431 268 491,P 58429 268 111)] (P 0 0 0,P 0 0 0).
Local Definition checked f i :=
  let (outp,inp) := lane i in
  ResultCheck.atw_b f inp 1 &&
  ResultCheck.drives_b f outp 1 (VExprBinOp VBinBOr (node (id inp)) (RobFlags.field i 5)).
Local Lemma wires i : (i<8)%nat ->
  let (outp,inp):=lane i in
  Result.atw inp 1 /\
  Result.drives outp 1 (VExprBinOp VBinBOr (node (id inp)) (RobFlags.field i 5)).
Proof.
 intro I.
 assert (C:(let f:=ResultCheck.cache (List.app (List.repeat false 268) [true]) in
            forallb (checked f) (seq 0 8))=true) by (vm_compute;reflexivity).
 cbv zeta in C. apply forallb_forall with (x:=i) in C;[|apply in_seq;lia].
 unfold checked in C. destruct (lane i) as [outp inp].
 apply andb_prop in C as [X Y].
 exact (conj (ResultCheck.atw_ok _ _ _ X) (ResultCheck.drives_ok _ _ _ _ Y)).
Qed.
Lemma mark i : (i<8)%nat -> RobFlags.on st i 5=true -> flag st (flush (names i))=true.
Proof.
 intros I A.
 pose proof (wires i I) as C.
 destruct i as [|i];[cbn [lane nth] in C;
   exact (ReadRoute.bit_value _ _ _ _ (signal 0 58209 458 58208 54 I (proj1 C) (proj2 C) A))|].
 destruct i as [|i];[cbn [lane nth] in C;
   exact (ReadRoute.bit_value _ _ _ _ (signal 1 58240 467 58239 69 I (proj1 C) (proj2 C) A))|].
 destruct i as [|i];[cbn [lane nth] in C;
   exact (ReadRoute.bit_value _ _ _ _ (signal 2 58273 471 58272 76 I (proj1 C) (proj2 C) A))|].
 destruct i as [|i];[cbn [lane nth] in C;
   exact (ReadRoute.bit_value _ _ _ _ (signal 3 58304 475 58303 83 I (proj1 C) (proj2 C) A))|].
 destruct i as [|i];[cbn [lane nth] in C;
   exact (ReadRoute.bit_value _ _ _ _ (signal 4 58336 479 58335 90 I (proj1 C) (proj2 C) A))|].
 destruct i as [|i];[cbn [lane nth] in C;
   exact (ReadRoute.bit_value _ _ _ _ (signal 5 58367 483 58366 97 I (proj1 C) (proj2 C) A))|].
 destruct i as [|i];[cbn [lane nth] in C;
   exact (ReadRoute.bit_value _ _ _ _ (signal 6 58399 487 58398 104 I (proj1 C) (proj2 C) A))|].
 destruct i as [|i];[cbn [lane nth] in C;
   exact (ReadRoute.bit_value _ _ _ _ (signal 7 58431 491 58429 111 I (proj1 C) (proj2 C) A))|].
 lia.
Qed.
Lemma force : RobFlags.on st O 5=true -> RobDone.single st=true -> flag st 89879=true.
Proof.
 intros A V.
 pose proof (signal O 89876 463 89875 60 ltac:(lia) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) A) as Y.
 pose proof (proj1 (CsrIrq.actual _ _ H)) as G.
 assert (Sel:PhysicalGuard.read d st 58454 true).
 { pose proof (tap_bit _ _ H 58454 286 41 ltac:(vm_compute;auto)) as Sel.
   destruct (flag st 58454);[exact Sel|].
   pose proof (LoadLogic.mux d st H 58583 296 549 8 58454 (RV.lit 8 1) (node 58582) false 1 _
     ltac:(vm_compute;reflexivity) ltac:(lia) Sel ltac:(split;[lia|reflexivity])
     (PhysicalPc.get _ _ H 58582 8 295 230 ltac:(vm_compute;auto))) as M.
   assert (W:word st 58583=word st 58582).
   { unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ (proj2 M)). reflexivity. }
   unfold RobDone.single in V. rewrite (RobGrant.single_mask _ _ H),V in W.
   assert (Bit:Z.testbit (word st 58582) (Z.of_nat O)=true) by (rewrite <- W;reflexivity).
   pose proof (proj2 (proj1 (proj1 (proj2 (RobDone.prefix_bit _ _ H O ltac:(lia) Bit) O (Nat.le_refl O))))) as Bad.
   rewrite (mark O ltac:(lia) A) in Bad. discriminate. }
 pose proof (CsrIrq.lor d st H 89878 269 585 89876 58447 _ _ ltac:(vm_compute;reflexivity) Y G) as X.
 exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land d st H 89879 287 110 58454 89878 _ _ ltac:(vm_compute;reflexivity) Sel X)).
Qed.
End Circuit.
Theorem clear start env s j i :
 DutTrace.legal start env s (S j) -> let old:=fst(s j) in
 Priority.event (env j) (env(S j)) old i -> word old 89879=0 ->
 RobFlags.on old i 5=false.
Proof.
 intros L old E Z. destruct (RobFlags.on old i 5) eqn:K;[|reflexivity].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (RobDone.event _ _ _ _ _ L E) as [_ [_ [A [_ [P F]]]]]. fold old in A,P,F.
 assert (V:RobDone.single old=true).
 { destruct (RobDone.single old) eqn:T;[reflexivity|].
   pose proof (proj2 (proj1 (proj1 (proj2 (P eq_refl) i (Nat.le_refl i))))) as M.
   rewrite (mark d old H i (proj1 (RobPhysical.event _ _ _ _ _ L E)) K) in M. discriminate. }
 assert (X:i=O).
 { unfold RobDone.single in V. apply orb_true_iff in V as [T|T];[exact (A T)|exact (proj1 (F T))]. }
 subst i. pose proof (force d old H K V) as G. unfold flag in G. rewrite Z in G. discriminate.
Qed.
Theorem protected start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 word (fst(s j)) 89879=0 -> SqNextGeneration.protected s j i.
Proof.
 intros L E F. exact (proj1 (SqNextGeneration.event _ _ _ _ _ L E) (clear _ _ _ _ _ L E F)).
Qed.
End CommitNoFlush.
