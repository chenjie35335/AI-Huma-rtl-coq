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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack .
From Huma Require Import HumaDutStqFastTypeQBNow .
From Huma Require Import HumaDutStqFastTypeQBNowEdge HumaDutReclaim HumaDutStqFastTypeQBOrigin.
From Huma Require Import HumaDutStqFastTypeQBFire .
From Huma Require Import HumaDutStqFastTypeQBUnion HumaDutWbRobMask HumaDutStqFastTypeQIdCert.
From Huma Require Import HumaDutStqFastTypeQBGrantTree HumaDutStqFastTypeQBNow HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQCutTag HumaDutReclaim.
From Huma Require Import HumaDutStqFastTypeQBCpRead HumaDutStqFastTypeQBUnion.
From Huma Require Import HumaDutStqFastTypeQBCpPins .
Module StqFastTypeQBCpWrite.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBPrefix StqFastTypeQBFire StqFastTypeQBCpPins.
Definition choose st j i:=tag st i (Z.of_nat (S j)) && (lane st i && fire st).
Definition feed st j i k:=(mask_before st i k || tag st i k) && choose st j i.
Fixpoint accum st j i k:= match i with
 | O=>feed st j O k
 | S t=>accum st j t k || feed st j (S t) k end.
Section Network.
Context {d st} (H:observed d st) (j:nat) (J:(j<31)%nat).
Lemma chosen i : (i<8)%nat -> ev d st (send i j)=value 1 (Z.b2z (choose st j i)).
Proof.
 intro I. pose proof (ReadZero.width_of _ _ _ (proj1 (proj2 (StqFastTypeQBUnion.links _ I)))) as A.
 pose proof (StqFastTypeQBCpRead.bit_at H _ (Z.of_nat (S j)) A ltac:(lia)) as B.
 destruct (StqFastTypeQBUnion.links _ I) as [G [D _]].
 pose proof (drive d st H _ 32 _ _ ltac:(lia) D (conjunction _ _ _ _ _ _ _
 (from_good d st 32 (op (grant i)) _ (PhysicalPc.get _ _ H _ _ _ _ G))
 (fill32 _ _ (sent H i I))) (Z.of_nat (S j)) ltac:(lia)) as X.
 unfold test in X. rewrite X in B. exact B.
Qed.
Lemma chunk i : (i<8)%nat -> models d st 32 (op (gate (pos i j))) (feed st j i).
Proof.
 intro I. destruct (links _ I) as (A&B&C). destruct (pins i j I J) as [D _].
 exact (relay d st _ 32 _ _ H ltac:(lia) D (conjunction _ _ _ _ _ _ _
   (relay d st _ 32 _ _ H ltac:(lia) C (disjunction _ _ _ _ _ _ _
     (from_good d st 32 (op (prior i)) _ (PhysicalPc.get _ _ H _ _ _ _ A))
     (from_good d st 32 (op (grant i)) _ (PhysicalPc.get _ _ H _ _ _ _ B))))
   (fill32 _ _ (chosen i I)))).
Qed.
Lemma combined i : (i<8)%nat -> models d st 32 (op (acc (pos i j))) (accum st j i).
Proof.
 induction i;intro I.
 - rewrite (base_gate j J). exact (chunk O I).
 - exact (relay d st _ 32 _ _ H ltac:(lia) (proj2 (pins _ _ I J))
   (disjunction _ _ _ _ _ _ _ (IHi ltac:(lia)) (chunk _ I))).
Qed.
End Network.
Lemma contribute st j b k : (b<8)%nat -> StqFastTypeQBOrigin.accepted st b ->
 tag st b (Z.of_nat (S j))=true -> (mask_before st b k || tag st b k)=true ->
 choose st j b=true /\ accum st j 7 k=true.
Proof.
 intros B [F [R [M A]]] T V. assert (C:choose st j b=true) by (unfold choose,fire;rewrite F,R,M,A,T;reflexivity).
 split;[exact C|]. assert (L:feed st j b k=true) by (unfold feed;rewrite C,V;reflexivity).
 assert (X:forall i,(b<=i)%nat -> accum st j i k=true).
 { intros i I. induction I.
   - destruct b;[exact L|]. cbn [accum]. rewrite L,orb_true_r;reflexivity.
   - cbn [accum]. rewrite IHI;reflexivity. }
 exact (X 7%nat ltac:(lia)).
Qed.
End StqFastTypeQBCpWrite.
