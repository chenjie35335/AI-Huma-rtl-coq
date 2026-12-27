From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutNpcDeepLoadTlbOne HumaDutNpcDeepLoadTlbRows HumaDutNpcDeepLoadTlbMerge
 HumaDutNpcDeepLoadTlbChannel HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepLoadTlbLane
 HumaDutNpcDeepLoadTlbSv32 HumaDutPtwNextDport HumaDutPtwNext.

From Huma Require Import HumaDutNpcDeepLoadTlbHitWay HumaDutNpcDeepStaTlbMode HumaDutPtwNextDCache
 HumaDutPtwNextDCacheRows HumaDutPtwNextDLayout.
From Huma Require Import HumaDutTrace HumaDutExLoadMux HumaDutNpcDeepLoadTlbCache
 HumaDutNpcDeepLoadTlbResident HumaDutNpcDeepStaTlbHistory HumaDutNpcDeepLoadTlbConsumed
 HumaDutPtwNextDCached HumaDutPtwNextDReady HumaDutPtwNextDrecords HumaDutPtwNextDWrite
 HumaDutPtwNextDrobHistory HumaDutPtwNextAligned HumaDutPtwNextValid HumaDutNpcDeepLoadTlbRecord
 HumaDutWalkNext HumaDutMatchPath HumaDutPtwNextDrob HumaDutStqStaMode.
Module PipelineLoadDataCapture.
Import NpcDeepLoadTlbOne NpcDeepLoadTlbChannel NpcDeepLoadTlbLane NpcDeepLoadTlbCache NpcDeepLoadTlbPort.
Definition event (s:nat->IFF) k n t :=
 let st:=fst(s k) in
 In (channel n) (PtwDrecords.channels false) /\ flag st (id (PtwDport.enabled (channel n)))=true /\
 PtwDCached.route s (channel n) k t /\
 (flag st (id (PtwDport.bypass(channel n)))=false ->
 exists q, 0<=q<64 /\ NpcDeepLoadTlbOne.chosen st n q=true /\ PtwDWrite.last_write s k q (S t)).
Lemma routed_event init env s k n: DutTrace.legal init env s k -> (0<k)%nat -> (n<4)%nat ->
 let st:=fst(s k) in
 NpcDeepLoadTlbLane.valid st (path_at n) -> StqStaMode.direct st=false ->
 exists t,event s k n t.
Proof.
 intros L K N st V D. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]]. fold st in H,U.
 rewrite <-NpcDeepLoadTlbSv32.mode in D.
 assert (M:In (channel n) (PtwDrecords.channels false)).
 { unfold channel. do 4 (destruct n as [|n];[first [left;reflexivity|right;left;reflexivity|right;right;left;reflexivity|right;right;right;left;reflexivity]|]);lia. }
 pose proof (enabled _ _ _ H N V D) as En.
 destruct (flag st (id (PtwDport.bypass(channel n)))) eqn:B.
 - destruct k as [|k];[lia|]. exists k. split;[exact M|]. split;[exact En|]. unfold PtwDCached.route. fold st. rewrite B. split;[reflexivity|discriminate].
 - assert (Hit:cached st n=true).
   { destruct (cached st n) eqn:C;[reflexivity|]. destruct (links _ N) as (_&_&_&_&A&F&G).
     rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ G
       (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ F))),
      (NpcDeepLoadTlbConsumed.seen _ _ _ H U N V D C),orb_true_r in B. discriminate. }
   destruct (table_hit _ _ _ H U N V D Hit B) as (q&Q&C&_).
   destruct (NpcDeepStaTlbHistory.synchronized _ _ _ _ _ L K Q
    (NpcDeepLoadTlbResident.current _ _ _ _ H N Q C)) as (u&W&_).
   destruct u as [|t];[pose proof (proj1 W);lia|].
   exists t. split;[exact M|]. split;[exact En|]. split;[|intros;exists q;auto].
   unfold PtwDCached.route. fold st. rewrite B. exists q. split;[|exact W].
   assert (I:In q PtwDLayout.ways).
   { apply in_map_iff. exists (Z.to_nat q). split;[lia|apply in_seq;lia]. }
   split;[exact I|]. destruct (list_at _ N) as (xs&X&E). exists (NpcDeepLoadTlbOne.out n),xs. split;[exact X|].
   apply (at_way _ _ _ _ _ H N Q C).
   + now rewrite E,<-in_rev.
   + intros p J. rewrite E,<-in_rev in J. unfold PtwDLayout.ways in J.
     apply in_map_iff in J as (a&<-&G). apply in_seq in G;lia.
Qed.
Theorem packet init env s j i k n t: DutTrace.legal init env s j -> (i<8)%nat -> (k<j)%nat ->
 NpcDeepLoadTlbRecord.origin s j i k n -> event s k n t ->
 (S t<=k)%nat /\ PtwValid.ready (fst(s(S t))) PtwValid.data_c=true /\
 WalkNext.data (fst(s j)) i=PtwAligned.packet (fst(s(S t))) false.
Proof.
 intros L I K O (M&E&R&_).
 pose proof (MatchPath.earlier _ _ _ _ k L ltac:(lia)) as P.
 pose proof (PtwDrecords.channel _ _ M) as C.
 split;[exact (PtwDCached.earlier _ _ _ _ R)|]. split;[exact (PtwDReady.from_port _ _ _ _ _ _ P C R)|].
 rewrite (PtwDrobHistory.delivered _ _ _ _ _ _ _ L I O).
 exact (PtwDCached.delivered _ _ _ _ _ _ P C E R).
Qed.
End PipelineLoadDataCapture.
