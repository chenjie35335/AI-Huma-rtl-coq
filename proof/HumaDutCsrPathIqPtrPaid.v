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
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathFreeFire.

From Huma Require Import HumaDutStqFastTypeQBDSample.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutCsrPathIqVersionWriter
 HumaDutStqFastTypeQBOrder HumaDutCsrPathLimitArrival HumaDutReclaim HumaDutDest HumaDutRobFlags.
From Huma Require Import HumaDutCsrPathFreeClaim.

From Huma Require Import HumaDutWbRobNonzero.
From Huma Require Import HumaDutRobDonePhysical.

From Huma Require Import HumaDutCsrPathFreeFire HumaDutRobDoneHistory.

From Huma Require Import HumaDutCsrPathIqPaid HumaDutCsrPathIqFault HumaDutCsrPathIqHit
 HumaDutCsrPathMarkerReplay HumaDutCsrPathIqIntent HumaDutCsrPathIqArrive HumaDutCsrPathIqRetired
 HumaDutCsrPathIqPrefix HumaDutCsrPathIqRollOrder HumaDutWbRobNonzero HumaDutWbRobCommit
 HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQBLaneOrder HumaDutStqFastTypeQBBirth
 HumaDutStqFastTypeQBPaidResident HumaDutRobDoneSpan HumaDutRobMask HumaDutGprOrigin
 HumaDutGprOriginCert HumaDutCsrIrq.
From Huma Require Import HumaDutCsrPathIqPtrUsed HumaDutWbRobEnqueue HumaDutWbRobOrdinary.
Module CsrPathIqPtrPaid.
Import CsrPathFreeFire CsrPathFreeClaim CsrPathIqOrdered CsrPathIqVersionWriter WbRobRetained
 GprOriginCert StqFastTypeQBOrder CsrPathIqPtrUsed.
Lemma paid init env s j h p b a d:
 DutTrace.legal init env s j -> retired s j h ->
 StqFastTypeQBBirth.branch env s j (RobPhysical.index (fst(s j)) h) a b ->
 StqFastTypeQBDSample.sampling env s a b d p -> used (fst(s p)) b=true ->
 CsrIrq.taken (fst(s j))=false -> RobFlags.exceptions (fst(s j)) h=false ->
 alloc (fst(s j)) h=true.
Proof.
 intros L J G Sa X Irq F. destruct j as [|j];[destruct J;lia|].
 destruct a as [|t];[destruct Sa as [T _];lia|].
 set (n:=RobPhysical.index (fst(s(S j))) h) in *.
 pose proof (proj1 (StqFastTypeQBPaidResident.current _ _ _ _ _ _ G)) as N.
 destruct G as [[T [C U]] I].
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 destruct (Frame.at_edge _ _ _ _ Lt) as [f O].
 assert (A:WbRobNonzero.allocated_lane s (S j) n t b).
 { split;[|exact I]. split;[lia|]. exact (conj (proj1 (WbRobEnqueue.selected _ _ _ _ O N I)) U). }
 destruct (Frame.at_edge _ _ _ _ L) as [g H].
 destruct (RobSpan.spec _ _ H) as [Z Q]. assert (K:(h<8)%nat) by (destruct J;lia).

 pose proof (proj1 (proj1 I)) as Ib. pose proof (proj1 Sa) as Pos.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p Lt ltac:(lia))) as [c H0].
 rewrite (permits _ _ _ H0 Ib) in X. apply andb_prop in X as [X El]. apply negb_true_iff in El.
 assert (Src:GprOrigin.source s (S j) h=WbRobOrdinary.packet s t b).
 { unfold GprOrigin.source. fold n. exact (CsrPathIqPaid.replay _ _ _ _ _ _ _ L N A
    ltac:(intros q Y;exact (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ q L ltac:(lia)) (proj1 (C q Y))))). }
 pose proof (DutEdge.previous _ _ _ _ Lt) as LP.
 destruct (CsrPathIqIntent.encode _ _ _ _ _ _ _ _ LP Ib Sa X) as (En&Dis&_).
 rewrite <-Src,<- (GprOrigin.read _ _ _ _ _ Permit L K) in En.
 rewrite <-Src,<- (GprOrigin.read _ _ _ _ _ Suppress L K) in Dis.
 assert (P:RobFlags.on (fst(s(S j))) h 85=true) by exact (proj2 (Z.eqb_eq _ _) En).
 assert (S0:RobFlags.on (fst(s(S j))) h 86=false) by exact (proj2 (Z.eqb_neq _ _) Dis).
 assert (Reg:RobFlags.retire (fst(s(S j))) h=true) by exact (proj2 (Z.eqb_eq _ _) (proj2 (Q h) (proj2 J))).
 unfold alloc,Reclaim.enabled. rewrite (RobFlags.evaluate _ _ H _ _ K (RobFlags.checked _ K)),(RobMask.mask_bit _ _ H _ K).
 unfold RobFlags.allowed. rewrite Reg,F,Irq,P,S0.
 change (negb (StqWrite.cut (word (fst(s(S j))) (Dest.row h)) 87 1=?1)=true).
 rewrite (CsrPathMarkerReplay.read _ _ _ _ _ L K),Src.
 destruct (CsrPathIqHit.launch _ _ _ _ H0 Ib X) as (_&V&Z0&_).
 destruct Sa as (_&Pow&Take&_&Hold&_).
 rewrite (CsrPathLimitArrival.written _ _ _ t b p LP Ib
   ltac:(split;[lia|];refine (conj Pow (conj Take (conj V (conj Z0 _))));intros x W;apply Hold;lia)),El. reflexivity.
Qed.
Definition clean (s:nat->IFF) j h k i:=(j<k)%nat /\ flag (fst(s j)) 89879=false \/ j=k /\ (h<i)%nat.
Theorem earlier init env s k i p m q b :
 DutTrace.legal init env s k ->
 RobHistory.redirects env s k -> retired s k i -> writer env s k i p m ->
 (b<8)%nat -> younger q b p m -> used (fst(s q)) b=true ->
 StqFastTypeQBNoKill.safe env s q p -> exists j h,retired s j h /\ clean s j h k i /\ writer env s j h q b /\ alloc (fst(s j)) h=true.
Proof.
 intros L D A W I Y X T.
 destruct (source_generation _ _ _ _ _ _ _ L D A W) as (t&d&G&P).
 pose proof (proj1 (proj1 G)) as U. pose proof (proj1 (proj2 G)) as V.
 pose proof P as (Z&H&J&_&F&_).
 pose proof Y as Y0. unfold younger in Y0.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 assert (S0:StqFastTypeQBNoKill.safe env s q (S t)).
 { intros x K. destruct (Nat.lt_ge_cases x p);[apply T;lia|]. split.
   - destruct (Nat.eq_dec x p) as [->|];[exact H|exact (proj1 (F x ltac:(lia)))].
   - exact (CsrPathIqPrefix.before init env s p t m Lt (proj1 V)
       (StqFastTypeQBLaneOrder.active_offer _ _ _ _ _ Lt V)
       ltac:(lia) ltac:(intros;apply F;lia) x ltac:(lia)). }
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L ltac:(lia))) as [f O].
 pose proof X as X0. rewrite (permits _ _ _ O I) in X0. apply andb_prop in X0 as [X0 _].
 pose proof (proj1 (CsrPathIqHit.launch _ _ _ _ O I X0)) as S1.
 destruct (CsrPathIqArrive.before _ _ _ _ _ _ _ _ _ Lt V P I Y S1 S0) as (a&e&Q&Act&Sa&Y1).
 destruct (CsrPathIqRetired.before init env s k i a b (S t) m L A G Y1 Act
    ltac:(intros x M;apply S0;lia)) as (j&h&E&C&Br).
 assert (K:(j<=k)%nat) by lia.
 pose proof (WbRobRetained.prefix _ _ _ _ j L K) as Lj.
 destruct (Frame.at_edge _ _ _ _ Lj) as [w Wj].
 assert (U0:flag (fst(s j)) 89879=false \/ (S h<RobSpan.count (fst(s j)))%nat).
 { destruct C as [[_ Nil]|[-> M]];[left;exact Nil|right;destruct A;lia]. }
 
 destruct (CsrPathIqFault.clean _ _ Wj h (proj2 E) U0) as [IRQ No].
 exists j,h. exact (conj E (conj C (conj (CsrPathIqRollOrder.sampled _ _ _ _ _ _ _ _ _ Lj Br Sa)
   (paid _ _ _ _ _ _ _ _ _ Lj E Br Sa X IRQ No)))).
Qed.
End CsrPathIqPtrPaid.
