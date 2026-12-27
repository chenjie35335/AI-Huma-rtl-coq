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
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
Module MemoryValid.
Definition lane i := Tap 173650 8 (Some (Z.of_nat i)) 298 1056.
Lemma live start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let st := fst (snapshots j) in
  (prior st i st_en st_en_in = 1 \/ prior st i ld_en ld_en_in = 1) ->
  EdgeRetire.rob_valid st i = 1.
Proof.
  intros L N st [S|X].
  - destruct (StqTrace.on_trace _ _ _ _ _ L N) as [_ [E _]].
    pose proof (StqProtocol.decoded _ _ _ _ _ L N) as F. fold st in E,F. rewrite E,F in S.
    unfold StqProtocol.committing,StqCommit.rob_store,HumaStore.is_store in S.
    cbn [HumaStore.retire] in S. destruct (EdgeRetire.rob_valid st i =? 1) eqn:V;
      [now apply Z.eqb_eq|discriminate].
  - pose proof (LdTrace.on_trace _ _ _ _ i L N) as E. fold st in E. rewrite E in X.
    unfold LdEnable.valid in X. destruct (EdgeRetire.rob_valid st i =? 1) eqn:V;
      [now apply Z.eqb_eq|discriminate].
Qed.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Variable b : bool.
Hypothesis R : rd d st 2 = value 1 (Z.b2z b).
Lemma report g j k pk nk a pa na e pe ne :
  located pe ne e 1 ->
  row_at cells pa na = Some (eqn a (VExprBinOp VBinLAnd (node 2) (node e))) ->
  row_at cells pk nk = Some (eqn k (VExprCond (node a) (RV.lit 1 1) (RV.lit 1 0))) ->
  row_at outputs 0 j = Some (eqn g (node k)) ->
  DutTrace.signal st g 1 1 -> b = true /\ word st e = 1.
Proof.
  intros T A K G [_ X].
  pose proof (CsrIrq.land d st H _ _ _ _ _ b _ A R (tap_bit _ _ H _ _ _ T)) as U.
  destruct (b && flag st e) eqn:Y.
  - apply andb_true_iff in Y as [B V]. split;[exact B|now apply Z.eqb_eq].
  - exfalso. assert (J : rd d st k = value 1 0).
    { apply (compute _ _ H _ _ _ _ _ _ K).
      unfold ev,RV.resize,RV.cast,node. cbn [evalExpr].
      unfold PhysicalGuard.read in U. rewrite U. reflexivity. }
    assert (P : NS.rhs d st (eqn g (node k)) = one 0).
    { unfold NS.rhs,eqn,RV.resize,RV.cast,node. cbn [RV.rhs evalExpr].
      unfold rd in J. now rewrite J. }
    pose proof (NS.driver_value _ _ _ _ _ _ _ (expose _ _ H) G eq_refl (output_decl _ _ H _ _ _ G) P) as Z.
    change (sfind g st = one 0) in Z. rewrite Z in X. discriminate.
Qed.
Lemma valid i j v : (i<8)%nat -> proper 1 (lane i) ->
  row_at outputs 0 j = Some (eqn v (tap_expr 1 (lane i))) ->
  b = true -> EdgeRetire.rob_valid st i = 1 -> DutTrace.signal st v 1 1.
Proof.
  intros N T G B V. subst b.
  destruct (PhysicalPc.get _ _ H 58583 8 296 549 ltac:(vm_compute;auto)) as [D E].
  pose proof (EdgeRetire.masked_value _ _ true _ H R D E) as W.
  rewrite (proj1 (typed _ _ H 298 1056 173650 8 ltac:(vm_compute;auto))) in W.
  assert (Y : word st 173650 = word st 58583) by (unfold word at 1;rewrite W;reflexivity).
  pose proof (proj2 (good_tap _ _ H 1 _ ltac:(lia) T)) as M.
  change (ev d st (tap_expr 1 (lane i)) = value 1 (bitSlice (word st 173650) (Z.of_nat i) (Z.of_nat i+1))) in M.
  unfold EdgeRetire.rob_valid in V. rewrite Y,V in M.
  split;[cbn;lia|]. apply (NS.driver_value _ _ _ _ _ _ _ (expose _ _ H) G eq_refl (output_decl _ _ H _ _ _ G)).
  exact (resize_same d st 1 _ 1 ltac:(lia) ltac:(cbn;lia) M).
Qed.
End Run.
Definition port i := nth (114+2*i) assert_ports (0,0).
Definition access st i e :=
  prior st i st_en st_en_in = word st e \/ prior st i ld_en ld_en_in = word st e.
Lemma check start env snapshots j u i g k pk nk a pa na e pe ne :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  port u = (g,g+1) -> proper 1 (lane i) ->
  (forall st, access st i e) ->
  located pe ne e 1 ->
  row_at cells pa na = Some (eqn a (VExprBinOp VBinLAnd (node 2) (node e))) ->
  row_at cells pk nk = Some (eqn k (VExprCond (node a) (RV.lit 1 1) (RV.lit 1 0))) ->
  row_at outputs 0 (228+4*u) = Some (eqn g (node k)) ->
  row_at outputs 0 (229+4*u) = Some (eqn (g+1) (tap_expr 1 (lane i))) ->
  DutTrace.guarded (fst (snapshots j)) (port u).
Proof.
  intros L N U P X T A K G V. rewrite U. intro F.
  destruct (DutInput.at_edge _ _ _ _ L) as [d [H [I D]]].
  destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
  change (0 <= z < 2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  assert (Y : exists b, z=Z.b2z b).
  { assert (z=0 \/ z=1) as [-> | ->] by lia; [exists false|exists true];reflexivity. }
  destruct Y as [b ->]. pose proof (eq_trans (I _ _ _ Retire.reset_row) Z) as R.
  destruct (report _ _ H b R _ _ _ _ _ _ _ _ _ _ _ T A K G F) as [M W].
  apply (valid _ _ H b R _ _ _ N P V M). apply (live _ _ _ _ _ L N).
  specialize (X (fst (snapshots j))). unfold access in X. now rewrite W in X.
Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  forall u, (u < 16)%nat -> DutTrace.guarded (fst (snapshots j)) (port u).
Proof.
  intros L u N.
  destruct u as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|u]]]]]]]]]]]]]]]].
  - apply (check _ _ _ _ 0 0 364900 335303 329 484 200476 325 201 174742 322 753 L);
      [lia|vm_compute;reflexivity|vm_compute;repeat constructor;discriminate|
       intro st;left;reflexivity|vm_compute;auto|vm_compute;reflexivity|
       vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
  - apply (check _ _ _ _ 1 0 364904 335301 309 294 200510 306 514 177057 302 843 L);
      [lia|vm_compute;reflexivity|vm_compute;repeat constructor;discriminate|
       intro st;right;reflexivity|vm_compute;auto|vm_compute;reflexivity|
       vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
  - apply (check _ _ _ _ 2 1 364912 335022 348 264 201324 346 173 174785 343 161 L);
      [lia|vm_compute;reflexivity|vm_compute;repeat constructor;discriminate|
       intro st;left;reflexivity|vm_compute;auto|vm_compute;reflexivity|
       vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
  - apply (check _ _ _ _ 3 1 364916 335021 309 295 201359 306 515 177069 302 844 L);
      [lia|vm_compute;reflexivity|vm_compute;repeat constructor;discriminate|
       intro st;right;reflexivity|vm_compute;auto|vm_compute;reflexivity|
       vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
  - apply (check _ _ _ _ 4 2 364924 334868 356 180 202173 355 358 174826 352 217 L);
      [lia|vm_compute;reflexivity|vm_compute;repeat constructor;discriminate|
       intro st;left;reflexivity|vm_compute;auto|vm_compute;reflexivity|
       vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
  - apply (check _ _ _ _ 5 2 364928 334867 309 296 202207 306 516 177081 302 845 L);
      [lia|vm_compute;reflexivity|vm_compute;repeat constructor;discriminate|
       intro st;right;reflexivity|vm_compute;auto|vm_compute;reflexivity|
       vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
  - apply (check _ _ _ _ 6 3 364936 334840 359 107 203021 358 214 174866 357 320 L);
      [lia|vm_compute;reflexivity|vm_compute;repeat constructor;discriminate|
       intro st;left;reflexivity|vm_compute;auto|vm_compute;reflexivity|
       vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
  - apply (check _ _ _ _ 7 3 364940 334839 309 297 203055 306 517 177092 302 846 L);
      [lia|vm_compute;reflexivity|vm_compute;repeat constructor;discriminate|
       intro st;right;reflexivity|vm_compute;auto|vm_compute;reflexivity|
       vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
  - apply (check _ _ _ _ 8 4 364948 334520 365 139 203687 360 538 174907 360 106 L);
      [lia|vm_compute;reflexivity|vm_compute;repeat constructor;discriminate|
       intro st;left;reflexivity|vm_compute;auto|vm_compute;reflexivity|
       vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
  - apply (check _ _ _ _ 9 4 364952 334519 309 298 203720 306 518 177103 302 847 L);
      [lia|vm_compute;reflexivity|vm_compute;repeat constructor;discriminate|
       intro st;right;reflexivity|vm_compute;auto|vm_compute;reflexivity|
       vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
  - apply (check _ _ _ _ 10 5 364962 334403 381 600 204606 380 225 174944 378 39 L);
      [lia|vm_compute;reflexivity|vm_compute;repeat constructor;discriminate|
       intro st;left;reflexivity|vm_compute;auto|vm_compute;reflexivity|
       vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
  - apply (check _ _ _ _ 11 5 364966 334401 309 299 204632 306 519 177114 302 848 L);
      [lia|vm_compute;reflexivity|vm_compute;repeat constructor;discriminate|
       intro st;right;reflexivity|vm_compute;auto|vm_compute;reflexivity|
       vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
  - apply (check _ _ _ _ 12 6 364974 334380 386 279 205516 384 297 174981 383 768 L);
      [lia|vm_compute;reflexivity|vm_compute;repeat constructor;discriminate|
       intro st;left;reflexivity|vm_compute;auto|vm_compute;reflexivity|
       vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
  - apply (check _ _ _ _ 13 6 364978 334379 309 300 205542 306 520 177125 302 849 L);
      [lia|vm_compute;reflexivity|vm_compute;repeat constructor;discriminate|
       intro st;right;reflexivity|vm_compute;auto|vm_compute;reflexivity|
       vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
  - apply (check _ _ _ _ 14 7 364986 334358 392 876 206102 391 506 175021 388 385 L);
      [lia|vm_compute;reflexivity|vm_compute;repeat constructor;discriminate|
       intro st;left;reflexivity|vm_compute;auto|vm_compute;reflexivity|
       vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
  - apply (check _ _ _ _ 15 7 364990 334357 309 301 206125 306 521 177138 302 850 L);
      [lia|vm_compute;reflexivity|vm_compute;repeat constructor;discriminate|
       intro st;right;reflexivity|vm_compute;auto|vm_compute;reflexivity|
       vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
  - lia.
Qed.
End MemoryValid.
