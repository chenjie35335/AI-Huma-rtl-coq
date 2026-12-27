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
From Huma Require Import HumaDutNpcDeepStaTlbResident HumaDutNpcDeepStaTlbOne
 HumaDutNpcDeepStaTlbChannel HumaDutNpcDeepStaTlbCache HumaDutNpcDeepStaTlbBitmap
 HumaDutPc HumaDutMatchFtqLogic HumaDutPtwNextTags.
Module PipelineDportNonzero.
Lemma winner st m xs q:PtwDCache.selected st m xs=Some q ->
 In q (map PtwDCache.n xs) /\ (pick st 1 (ReadZero.t m 64 q)=?1)=true.
Proof.
 induction xs as [|x xs IH];[discriminate|]. cbn [PtwDCache.selected].
 destruct (pick st 1 (PtwDCache.mask m x)=?1) eqn:C.
 - intro V. injection V as <-. split;[now left|exact C].
 - intro V. destruct (IH V) as [B A]. split;[now right|exact A].
Qed.
Lemma masks d st c:observed d st -> In c PtwDport.channels ->
 exists m xs, In (c,m,xs) PtwDCacheRows.table /\ map PtwDCache.n xs=rev PtwDLayout.ways /\
 (forall q,0<=q<64 -> (pick st 1 (ReadZero.t m 64 q)=?1)=true -> NpcDeepStaTlbBitmap.present st q=true).
Proof.
 intros H C. destruct (In_nth _ _ (PtwDport.Port (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)) C) as (n&N&X).
 change (n<7)%nat in N. destruct (lt_dec n 4) as [A|A].
 - assert (E:c=NpcDeepLoadTlbChannel.channel n) by (rewrite <-X;do 4 (destruct n;[reflexivity|]);lia).
   destruct (NpcDeepLoadTlbCache.list_at _ A) as (xs&B&R).
   rewrite E. exists (NpcDeepLoadTlbOne.out n),xs. split;[exact B|]. split;[exact R|].
   intros q Q. exact (NpcDeepLoadTlbResident.current _ _ _ _ H A Q).
 - assert (B:(n-4<3)%nat) by lia.
   assert (E:c=NpcDeepStaTlbChannel.channel (n-4)) by (rewrite <-X;do 7 (destruct n;[first [lia|reflexivity]|]);lia).
   destruct (NpcDeepStaTlbCache.list_at _ B) as (xs&Y&R).
   rewrite E. exists (NpcDeepStaTlbOne.out (n-4)),xs. split;[exact Y|]. split;[exact R|].
   intros q Q. exact (NpcDeepStaTlbResident.current _ _ _ _ H B Q).
Qed.
Theorem packet init env s k c:DutTrace.legal init env s k -> (0<k)%nat ->
 In c PtwDport.channels -> let st:=fst(s k) in word st (id(PtwDport.result c))<>0 ->
 exists t,(S t<=k)%nat /\ PtwAligned.consistent (word st (id(PtwDport.result c)))
  (PtwTags.stored_r (fst(s(S t))) false) (PtwTags.stored_v (fst(s(S t))) false).
Proof.
 intros L K C st Z0. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]]. fold st in H,U.
 assert (E:flag st (id(PtwDport.enabled c))=true).
 { destruct (flag _ _) eqn:B;[reflexivity|].
   destruct (proj1 (Forall_forall _ _) PtwDport.wiring c C) as (P&_&_&_&_&M&O).
   pose proof (tap_bit _ _ H _ _ _ P) as X. rewrite B in X.
   exfalso. apply Z0. exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false _ 0 O
     ltac:(lia) X (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ M)) ltac:(split;[lia|reflexivity]))). }
 assert (R:exists t,PtwDCached.route s c k t).
 { unfold PtwDCached.route. cbv zeta. fold st. destruct (flag st (id(PtwDport.bypass c))) eqn:B.
   - exists (k-1)%nat. lia.
   - destruct (masks _ _ _ H C) as (m&xs&Y&W&F).
     rewrite (PtwDport.drive _ _ _ H U C E) in Z0. unfold PtwDport.payload in Z0. rewrite B in Z0.
     rewrite (PtwDCache.lookup _ _ H U _ _ _ C (PtwDCacheRows.verified _ _ _ Y) E B) in Z0.
     destruct (PtwDCache.selected _ _ _) as [q|] eqn:X;[|contradiction].
     destruct (winner _ _ _ _ X) as [I A]. rewrite W,<-in_rev in I.
     assert (Q:0<=q<64) by (unfold PtwDLayout.ways in I;apply in_map_iff in I as (r&<-&J);apply in_seq in J;lia).
     destruct (NpcDeepStaTlbHistory.synchronized _ _ _ _ _ L K Q (F q Q A)) as (u&G&_).
     destruct u as [|t];[pose proof (proj1 G);lia|]. exists t,q. split;[|exact G]. split;[exact I|]. now exists m,xs. }
 destruct R as [t R]. pose proof (PtwDCached.earlier _ _ _ _ R) as A.
 exists t. split;[exact A|]. unfold st. rewrite (PtwDCached.delivered _ _ _ _ _ _ L C E R).
 exact (PtwAligned.aligned _ _ _ _ false (MatchPath.earlier _ _ _ _ _ L A) (PtwDReady.from_port _ _ _ _ _ _ L C R)).
Qed.
End PipelineDportNonzero.
