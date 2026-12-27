From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutTrapLogic HumaDutReadRoute.

From Huma Require Import HumaDutResetOffers HumaDutNpcNextCache HumaDutRobDoneOffers.
From Huma Require Import HumaDutCsrPathFreeOffer.

From Huma Require Import HumaDutCsrPathFreeReq.
From Huma Require Import HumaDutCsrPathFreeFire.
From Huma Require Import HumaDutCsrPathWawPins.
From Huma Require Import HumaDutCsrPathWawReady HumaDutSpecMap.
From Huma Require Import HumaDutStqFastTypeQBDSample HumaDutCsrPathWawProducer HumaDutStqFastTypeQBDByBranch HumaDutStqFastTypeQBDLookup HumaDutStqFastTypeQBDByPins.
From Huma Require Import HumaDutGprPermitFlow HumaDutCsrPathOldLaunch HumaDutCsrPathOldLookup HumaDutCsrPathOldTree
 HumaDutStateNextInput HumaDutStateNextFresh HumaDutStqWrite HumaDutPc.
From Huma Require Import HumaDutStore HumaDutBus.
Import NativeStore Bus.
From Huma Require Import HumaDutStqFastTypeQBFireRoute HumaDutGuard HumaNative.
From Huma Require Import HumaDutCsrPathIqRatAlign HumaDutCsrPathIqRatCount HumaDutCsrPathIqRatFlow HumaDutCsrPathIqRatWriter
 HumaDutCsrPathIqPrepaid HumaDutCsrPathIqOrdered HumaDutCsrPathIqVersionWriter HumaDutCsrPathIqSampled HumaDutCsrPathIqDependency
 HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQBDVersion HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited
 HumaDutNpcDeepTagUnited HumaDutStateNextRetiredTag HumaDutExDivTrace HumaDutCsrPathIqVersion HumaDutCsrPathIqAmoTrace
 HumaDutCsrPathOldRelease HumaDutCsrPathIqByVersion HumaDutCsrPathOldMove HumaDutMoveShape HumaDutMoveFlow
 HumaDutCsrPathLimitArrival HumaDutReclaim HumaDutPrf HumaDutDest HumaDutRobFlags HumaDutStateNextPushPayload.
Module CsrPathIqLimitOrigin.
Import StqFastTypeQBDVersion CsrPathIqRatFlow CsrPathIqOrdered CsrPathIqVersionWriter StqFastTypeQBOrder.
Lemma earliest (f:nat->bool) m:
 (forall j,(j<m)%nat -> f j=false) \/
 (exists b,(b<m)%nat /\ f b=true /\ forall j,(j<b)%nat -> f j=false).
Proof.
 induction m as [|m IH];[left;intros;lia|].
 destruct IH as [E|(b&I&T&F)];[|right;exists b;repeat split;auto;lia].
 destruct (f m) eqn:X;[right;exists m;repeat split;auto;lia|].
 left. intros j J. destruct (Nat.eq_dec j m) as [->|];[exact X|apply E;lia].
Qed.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Hypothesis L:DutTrace.legal init env s k.
Hypothesis N:StqFastTypeQPlain.no_atomic s k.
Hypothesis P:StqFastTypeQBUnited.pending env s k.
Hypothesis R:ExDivTrace.rst env k=true.
Lemma aligned i p m r :
 retired s k i -> writer env s k i p m -> (i<8)%nat -> 0<r<32 ->
 read s k i r=read_at (fst(s p)) m r.
Proof.
 intros A W I B. pose proof (CsrPathIqDependency.automatic _ _ _ _ _ _ _ _ L N P A W ltac:(lia) B) as D.
 assert (T:(0<p<=k)%nat) by (destruct W as (t&d&[[T _] _]&[U _]);lia).
 rewrite (CsrPathIqVersion.sound _ _ _ _ i _ _ _ L (StateNextRetiredTag.run _ _ _ _ L R) ltac:(lia) B T D).
 destruct k;[destruct A;lia|exact (CsrPathIqRatAlign.version _ _ _ _ _ _ L I B)].
Qed.
Lemma origin i p m r :
 retired s k i -> writer env s k i p m -> (i<8)%nat -> 0<r<32 ->
 exists j h,(0<j<=k)%nat /\ ExDivTrace.rst env j=true /\ (h<8)%nat /\
 (j=k -> (h<=i)%nat) /\ read s j h r=StqFastTypeQBDLookup.mapped (fst(s p)) r.
Proof.
 intros A W I B. pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N P)) as D.
 destruct (earliest (SpecMap.hit (fst(s p)) r) m) as [E|(b&U&X&F)].
 - exists k,i. split;[destruct A;lia|]. split;[exact R|]. split;[exact I|]. split;[lia|].
   rewrite (aligned _ _ _ _ A W I B). exact (prior _ _ _ E).
 - assert (M:(m<8)%nat) by (destruct W as (t&d&T&_);exact (proj1 (proj1 (proj2 T)))).
   destruct (CsrPathIqPrepaid.earlier _ _ _ _ _ _ _ _ p b L D A W B ltac:(lia)
     ltac:(unfold younger;lia) X ltac:(intros x T;lia)) as (j&h&J&A'&I'&_&W').
   unfold younger in J. assert (K:(0<j<=k)%nat) by (destruct A';lia).
   pose proof (WbRobRetained.prefix _ _ _ _ j L ltac:(lia)) as V.
   assert (R':ExDivTrace.rst env j=true).
   { destruct (Nat.eq_dec j k) as [->|Q];[exact R|].
     destruct (CsrPathIqSampled.active _ _ _ _ _ _ _ L D A W) as [T T0].
     assert (G:(p<j)%nat) by (destruct W' as (t&d&[[G _] _]&[Y _]);lia).
     apply Z.eqb_eq. exact (T0 j ltac:(lia)). }
   exists j,h. split;[exact K|]. split;[exact R'|]. split;[exact I'|]. split;[lia|].
   pose proof (CsrPathIqDependency.automatic _ _ _ _ _ _ _ _ V
     ltac:(intros q a U0;apply N;lia) ltac:(intros q U0;apply P;lia) A' W' ltac:(lia) B) as Lk.
   assert (T:(0<p<=j)%nat) by (destruct W' as (t&d&[[G _] _]&[Y _]);lia).
   rewrite <- (prior _ b _ F),(CsrPathIqVersion.sound _ _ _ _ h _ _ _ V
      (StateNextRetiredTag.run _ _ _ _ V R') ltac:(lia) B T Lk).
   destruct j;[lia|exact (CsrPathIqRatAlign.version _ _ _ _ _ _ V I' B)].
Qed.
End Run.
End CsrPathIqLimitOrigin.
