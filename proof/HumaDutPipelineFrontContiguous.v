From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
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
Import Bus ReadZero.

From Huma Require Import HumaDutArbBus HumaDutLoadCore HumaDutStqWrite.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutCsrIrq.
Import ReadZero.

From Huma Require Import HumaDutNpcDeepJalPdVector HumaDutReadRoute HumaDutRobDoneGrant
 HumaDutReclaim.


From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqTruncate HumaDutNpcDeepJalIqForward
 HumaDutNpcDeepJalIqFirst HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqKeep
 HumaDutNpcDeepJalIbRank HumaDutWbRobRetained HumaDutFrontPacket HumaDutFrontStage HumaDutMatchFront
 HumaDutStore HumaDutMatchHold HumaDutTrace HumaDutNpcDeepJalIqGroup HumaDutWalkNextIqOrigin.
From Huma Require Import HumaDutPipelineFrontPrefix.
Module PipelineFrontContiguous.
Import NativeStore NpcDeepJalIqStop NpcDeepJalIqKeep NpcDeepJalIqHeld MatchFront.
Lemma zero_pad l i:1<l<8 -> l<=i<8 -> field (pack l) i 1=Some None.
Proof.
 intros L I. replace l with (Z.of_nat (Z.to_nat l)) by lia. replace i with (Z.of_nat (Z.to_nat i)) by lia.
 remember (Z.to_nat l) as n. remember (Z.to_nat i) as m.
 do 2 (destruct n;[lia|]). do 6 (destruct n;[do 8 (destruct m;[first [vm_compute;reflexivity|lia]|]);lia|]);lia.
Qed.
Lemma clear d st l u : observed d st -> 0<=l<8 -> 0<u<l ->
 flag st (fresh l)=true -> PhysicalGuard.read d st (red u) false.
Proof.
 intros H L U F.
 assert (N:forall i,0<=i<u -> flag st (key (stop i))=false).
 { intros i I. destruct (flag st (key (stop i))) eqn:D;[|reflexivity].
   pose proof (cutoff _ _ _ i H L ltac:(lia) D);congruence. }
 destruct (Z.eq_dec u 1) as [->|D].
 - pose proof (tap_bit d st H 173486 327 21 ltac:(vm_compute;auto)) as E.
   pose proof (N 0 ltac:(lia)) as V. change (flag st 173486=false) in V. now rewrite V in E.
 - assert (B:1<u<8) by lia. destruct (checks _ B) as [A [W T]].
   pose proof (ArbBus.evaluate d st _ H A) as V. rewrite W in V.
   destruct V as [R V].
   assert (Z:val st (pack u)=0).
   { apply Z.bits_inj. intro i. rewrite Z.bits_0.
     destruct (Z_lt_ge_dec i 0) as [I|I];[now apply Z.testbit_neg_r|].
     destruct (Z_lt_ge_dec i 8) as [J|J].
     2:{ destruct (Z.eq_dec (val st (pack u)) 0) as [->|M];[apply Z.bits_0|].
         apply Z.bits_above_log2;[lia|]. assert (Z.log2 (val st (pack u))<8) by (apply Z.log2_lt_pow2;lia). lia. }
     rewrite <-Reclaim.extract by lia.
     change ((StqWrite.cut (val st (pack u)) i 1=?1)=false).
     destruct (Z_lt_ge_dec i u) as [K|K].
     - rewrite (ArbBus.slice d st _ i 1 _ H A ltac:(lia) ltac:(lia) ltac:(rewrite W;lia) (locate _ i B ltac:(lia))).
       exact (N i ltac:(lia)).
     - rewrite (ArbBus.slice d st _ i 1 _ H A ltac:(lia) ltac:(lia) ltac:(rewrite W;lia) (zero_pad _ i B ltac:(lia))). reflexivity. }
   rewrite Z in V. apply (compute _ _ H _ _ _ _ _ _ T).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V. rewrite V. reflexivity.
Qed.
Lemma lower d st l u : observed d st -> 0<=l<8 -> 0<=u<l ->
 flag st (fresh l)=true -> word st (NpcDeepJalIqForward.delivered u)=1 -> flag st (fresh u)=true.
Proof.
 intros H L U F Y.
 assert (R:flag st (raw_valid u)=true).
 { rewrite (NpcDeepJalIqTruncate.raw _ _ H u ltac:(lia)), (NpcDeepJalIqTruncate.enabled _ _ H _ L F). unfold flag. rewrite Y. reflexivity. }
 destruct (Z.eq_dec u 0) as [->|D];[exact R|].
 destruct (select_lane u ltac:(lia)) as [X [A B]].
 pose proof (RobGrant.logical_not d st H _ _ _ _ false X (clear d st l u H L ltac:(lia) F)) as P.
 pose proof (ReadRoute.bit_value _ _ _ _ (CsrIrq.land d st H _ _ _ _ _ _ _ A (tap_bit _ _ H _ _ _ B) P)) as G.
 change (flag st (fresh u)=flag st (raw_valid u) && true) in G. now rewrite G,R.
Qed.

Theorem prefix init env s j q h k t p l u:
 DutTrace.legal init env s j -> FrontPacket.path env s j q h k t p ->
 (l<8)%nat -> NpcDeepJalIbRank.on (cycle s h) l=true -> (u<l)%nat ->
 NpcDeepJalIbRank.on (cycle s h) u=true.
Proof.
 intros L (T&J&_&_&A&_&O&_) B V U.
 assert (Bl:0<=Z.of_nat l<8) by lia.
 assert (Bu:0<=Z.of_nat u<8) by lia.
 pose proof (WbRobRetained.prefix _ _ _ _ h L ltac:(lia)) as Ph.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as Pk.
 pose proof (NpcDeepJalIqFirst.live _ _ _ _ _ _ Ph Bl A V) as M.
 rewrite (NpcDeepJalIqTrace.recovered _ _ _ _ _ _ _ Pk O) in M by lia.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as [dt Ht].
 pose proof (PipelineFrontPrefix.source dt _ (Z.of_nat l) (Z.of_nat u) Ht Bl ltac:(lia) M) as N.
 destruct (FrontStage.locate _ _ _ _ A) as [b R].
 pose proof (NpcDeepJalIqFirst.fresh_at _ _ _ _ _ _ _ Ph Bl R V) as X.
 unfold NpcDeepJalIbRank.on.
 rewrite (FrontStage.replay _ _ _ _ _ _ (fun a=>flag (cycle s a) (lane (Z.of_nat u))) Ph R).
 - destruct R as (D&Ready&SentB&_).
   pose proof (WbRobRetained.prefix _ _ _ _ b Ph D) as Pb.
   destruct (Frame.at_edge _ _ _ _ Pb) as [d H].
   rewrite (choice d (cycle s b) _ H Bu),Ready.
   apply (lower d (cycle s b) (Z.of_nat l) (Z.of_nat u) H Bl ltac:(lia) X).
   rewrite (NpcDeepJalIqForward.accepted _ _ _ _ _ _ Pb Bu SentB),
     (NpcDeepJalIqTrace.recovered _ _ _ _ _ _ _ Pk O) by lia. exact N.
 - intros a Pa [Y R0]. destruct (Frame.at_edge _ _ _ _ Pa) as [d H].
   rewrite (choice d (cycle s (S a)) _ H Bu),R0. exact (NpcDeepJalIqHeld.stored _ _ _ _ _ Pa Bu Y).
Qed.
End PipelineFrontContiguous.
