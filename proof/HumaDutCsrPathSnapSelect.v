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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecZero HumaDutSpecFlush HumaDutSpecTimeline HumaDutSpecCheckpoint
 HumaDutSpecAnchor HumaDutSpecMap HumaDutSpecLast HumaDutWbRobRetained.
From Huma Require Import HumaDutSpecBank0 HumaDutSpecChoose HumaDutSpecRegister HumaDutSpecRestore HumaDutSpecSnapshot HumaDutSpecClock HumaDutMoveSample HumaDutGprPermitPins HumaDutStateNextPriority.
Import StateNextMap MatchTree.
From Huma Require Import HumaDutSpecSavePins.
Import SpecSavePins.
From Huma Require Import HumaDutSpecSaveWires HumaDutSpecSavePort.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutResult HumaDutResultCheck HumaDutCsrPathOldLaunch.
From Huma Require Import HumaDutCsrPathSnapPins HumaDutStateNextExclusive.
Module CsrPathSnapSelect.
Import CsrPathSnapPins StateNextPriority.
Lemma size i:(i<256)%nat -> (1<=lanes i<=8)%nat.
Proof. intro I. unfold lanes. assert (B:(i/32<8)%nat) by (apply Nat.div_lt_upper_bound;lia). lia. Qed.
Lemma layout i:(i<256)%nat -> well (bundle i) /\ width_of_tree (bundle i)=8.
Proof.
 assert (A:(let rs:=MatchExtract.pages [534;535]%nat in forallb (fun i=>MatchExtract.ok rs (bundle i)) (seq 0 256))=true)
  by (vm_compute;reflexivity).
 intro I. split.
 - apply (MatchExtract.checked [534;535]%nat). cbv zeta in A.
   apply forallb_forall with (x:=i) in A;[exact A|apply in_seq;lia].
 - unfold bundle. pose proof (size _ I) as U. destruct (lanes i) as [|n];[lia|].
   do 8 (destruct n;[reflexivity|]);lia.
Qed.
Lemma seek i j:(i<256)%nat -> (j<lanes i)%nat ->
 MatchExtract.seek (bundle i) (Z.of_nat (7-j)) 1=Some (id (hit i j),0).
Proof.
 intros I J. unfold bundle. pose proof (size _ I) as U. destruct (lanes i) as [|n];[lia|].
 do 8 (destruct n;[repeat first [solve [lia] | destruct j;[reflexivity|]]|]);lia.
Qed.
Fixpoint low tr:=match tr with Zero w=>w | Cat u v=>Z.min (width_of_tree v) (low v) | _=>0 end.
Lemma trailing st tr k:0<=k<low tr -> Z.testbit (contents st tr) k=false.
Proof.
 induction tr as [w t|w|u U v V];cbn [low contents];intro K;[lia|apply Z.testbit_0_l|].
 unfold parts. rewrite Z.lor_spec,Z.shiftl_spec_low,Z.mod_pow2_bits_low,V by lia. reflexivity.
Qed.
Lemma bound i:(i<256)%nat -> low (bundle i)=8-Z.of_nat (lanes i).
Proof. intro I. unfold bundle. pose proof (size _ I) as U. destruct (lanes i) as [|n];[lia|]. do 8 (destruct n;[reflexivity|]);lia. Qed.
Lemma cert : forallb (fun z=>existsb (fun k=>firstbit (Z.of_nat z)=?2^Z.of_nat k) (seq 0 8)) (seq 1 255)=true.
Proof. vm_compute;reflexivity. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma vector q:(q<256)%nat -> flag st (id (control q))=true ->
 let z:=contents st (bundle q) in 0<z<256 /\ word st (id (vec q 0))=firstbit z.
Proof.
 intros Q0 F z. destruct (CsrPathSnapPins.wires _ Q0) as (_&Inv&Inc&D&Any&_).
 destruct (layout _ Q0) as (W&U).
 pose proof (MatchTree.evaluate _ _ _ H W) as G. rewrite U in G. fold z in G.
 pose proof G as [B Q]. change (0<=z<256) in B.
 unfold inv in Inv. unfold inc8 in Inc. unfold choose in D.
  assert (I : ev d st (op (vec q 2)) = value 8 (255-z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inv).
    apply resize_same;[lia|change (0<=255-z<256);lia|].
    pose proof (resize_same d st 8 _ _ ltac:(lia) B Q) as V.
    unfold ev in *. cbn [evalExpr]. now rewrite V. }
  assert (A : ev d st (op (vec q 1)) = value 8 (inc z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inc). unfold ev,RV.resize,RV.cast in *.
    cbn [evalExpr sfbits]. rewrite I.
    change (value 8 (Z.land (((255-z) mod 256 + 1) mod 256 mod 256) 255) = value 8 (inc z)).
    rewrite (Z.mod_small (255-z) 256 ltac:(lia)),Zmod_mod.
    change (value 8 (Z.land (inc z) (Z.ones 8)) = value 8 (inc z)).
    unfold inc. rewrite Z.land_ones by lia. now rewrite Zmod_mod. }
 assert (R:PhysicalGuard.read d st (id (control q)) (negb (z =? 0))).
 { apply (compute _ _ H _ _ _ _ _ _ Any).
   unfold any,ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite Q.
   change (value 1 (Z.land ((Z.b2z (negb (z mod 256 =? 0)) mod 2) mod 2) 1) =
      value 1 (Z.b2z (negb (z =? 0)))).
   rewrite (Z.mod_small _ _ B). destruct (z =? 0);reflexivity. }
 split.
 - change (flag st (id (control q))=true) in F. rewrite (ReadRoute.bit_value _ _ _ _ R) in F.
   apply negb_true_iff in F. apply Z.eqb_neq in F. lia.
 - apply (StateNextOnehot.band _ _ H _ _ _ _ _ D G).
   split;[apply Z.mod_pos_bound;lia|exact A].
Qed.
Lemma select i:(i<256)%nat -> flag st (id (control i))=true ->
 exists j,(j<lanes i)%nat /\ word st (id (vec i 0))=2^Z.of_nat (7-j) /\ flag st (id (producer j))=true.
Proof.
 intros I F. destruct (vector _ I F) as [B A].
 set (z:=contents st (bundle i)) in *.
 pose proof (proj1 (forallb_forall _ _) cert (Z.to_nat z) ltac:(apply in_seq;lia)) as V.
 apply existsb_exists in V as (k&K&Y). apply in_seq in K. apply Z.eqb_eq in Y. rewrite Z2Nat.id in Y by lia.
 assert (P:Z.testbit z (Z.of_nat k)=true).
 { pose proof (Z.pow2_bits_true (Z.of_nat k) ltac:(lia)) as X.
   rewrite <-Y in X. unfold firstbit in X. rewrite Z.land_spec in X. exact (proj1 (proj1 (andb_true_iff _ _) X)). }
 assert (J:(7-k<lanes i)%nat).
 { destruct (Nat.lt_ge_cases (7-k) (lanes i));[auto|].
   pose proof (trailing st (bundle i) (Z.of_nat k) ltac:(rewrite (bound _ I);lia)) as T. unfold z in P. congruence. }
 set (j:=(7-k)%nat) in *. assert (T:(7-j)%nat=k) by (unfold j;lia).
 exists j. split;[exact J|]. rewrite T. split;[exact (eq_trans A Y)|].
 destruct (layout _ I) as (W&U). destruct (CsrPathSnapPins.wires _ I) as (_&_&_&_&_&C&_).
 destruct (C j J) as [D E].
 pose proof (MatchExtract.extract st _ (Z.of_nat (7-j)) 1 _ _ W ltac:(lia) ltac:(lia) ltac:(lia) (seek _ _ I J)) as X.
 rewrite T in X. fold z in X. rewrite <-Reclaim.extract in P by lia.
 change ((MatchExtract.cut z (Z.of_nat k) 1=?1) = true) in P.
 rewrite X in P. unfold MatchExtract.cut in P. rewrite StqWrite.cut_zero,Z.mod_small in P by
   (try lia;exact (proj1 (PhysicalPc.get d st H _ _ _ _ (width_of _ _ _ D)))).
 assert (Q:atwidth (producer j) 1) by (apply SpecMap.ports;pose proof (size _ I);lia).
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ D (tap_bit _ _ H _ _ _ Q) (tap_bit _ _ H _ _ _ E)) as R.
 change (flag st (id (hit i j))=true) in P. rewrite (ReadRoute.bit_value _ _ _ _ R) in P.
 exact (proj1 (proj1 (andb_true_iff _ _) P)).
Qed.
End Circuit.
End CsrPathSnapSelect.
