From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutInput HumaDutRetire.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutReadRoute.
Import PrfEdge.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutArbKill.
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback HumaDutStqFastTypeQBHeldFirst
 HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQBHeldMul0 HumaDutStqFastTypeQBHeldMul2
 HumaDutStqFastTypeQBHeldDrain0 HumaDutStqFastTypeQBHeldDrain2 HumaDutStqFastTypeQBHeldPush0
 HumaDutStqFastTypeQBHeldPush2 HumaDutExMulReady HumaDutExMulAccept HumaDutExMulInsert
 HumaDutStqFastTypeQBHeldSlow HumaDutWbRobCommit.

From Huma Require Import HumaDutStqFastTypeQBHeldMulFf.
From Huma Require Import HumaDutNpcDeepLdIqLong HumaDutStqFastTypeQBHeldMulRoute0 HumaDutStqFastTypeQBHeldMulRoute2.
Module NpcDeepLdIqProduct.
Import NpcDeepLdIqLong.
Module M0.
Import StqFastTypeQBHeldMul0 StqFastTypeQBHeldDrain0 ExMulInsert.
Lemma trace init env s j :
 DutTrace.legal init env s j -> (0<j)%nat -> StqFastTypeQBHeldSlow.slow (fst(s j)) 0 ->
 picked s j 0.
Proof.
 intros L J D. change (flag (fst(s j)) 56672=true) in D.
 pose proof (proj1 (maintained _ _ _ _ L J)) as G.
 destruct (Frame.at_edge _ _ _ _ L) as [e E].
 destruct (StqFastTypeQBHeldMulRoute0.packet _ _ E G D) as [X Y].
 pose proof (proj2 (clear _ _ E G) D) as M.
 destruct j as [|j];[lia|]. pose proof (DutEdge.previous _ _ _ _ L) as U.
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ U) as [N|[B N]].
 { pose proof (StqFastTypeQBHeldFirst.reset _ _ _ _ _ L N ExMulReady.table0) as Z.
   change (word (fst(s(S j))) 236944=0) in Z. congruence. }
 pose proof (PrfEdge.running _ _ _ _ L N) as T.
 pose proof T as (d&h&H&_&R&Q&P).
 pose proof (proj1 (clear _ _ H (proj1 (maintained _ _ _ _ U B)))) as K.
 destruct (StqFastTypeQBHeldPush0.step _ _ H R K) as [_ W].
 pose proof ExMulReady.table0 as (_&_&_&C&_).
 pose proof (Capture.capture _ _ _ Q P _ _ _ C) as F.
 change (word (fst(s(S j))) 236944=word (fst(s j)) 324379) in F.
 rewrite F,W in M. destruct (flag (fst(s j)) 56683) eqn:A;[|discriminate].
 pose proof (proj1 (StqFastTypeQBHeldFeedback.high _ _ H (ReadZero.L 56683 325 113) (ReadZero.L 52738 296 92) (ReadZero.L 56682 322 694)
     ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A)) as I.
 pose proof (ExMulAccept.push0 _ _ H ExMulAccept.p0 (or_introl eq_refl) ExMulAccept.valid0 A K) as W0.
 destruct (StqFastTypeQBHeldMulFf.emit _ _ slot00 236259 236242 H valid00 W0 ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as [R0 R1].
 pose proof (StqFastTypeQBHeldMulFf.sample _ _ (ReadZero.L 324378 381 580) (ReadZero.L 56699 380 147) (ReadZero.L 56711 380 148) (ReadZero.L 236938 849 966)
    T ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate)) as U0.
 pose proof (proj1 (proj2 (ExMulCapture.p0 _ _ T))) as U1.
 destruct (launch0 _ _ _ _ U B I) as (k&Z&EM&D0&D1&V&Fire&Hold).
 refine (NpcDeepLdIqLong.link s (S j) 0 k j ltac:(lia) EM (eq_trans X (eq_trans U0 (eq_trans R0 D0)))
   (eq_trans Y (eq_trans U1 (eq_trans R1 D1))) V _ _).
 intros q O0. replace q with j by lia. exact (WbRobCommit.running _ _ _ _ U N).
split;[exact Fire|]. assert (K1:j=S k -> front s (S j) 0 k).
 { intros Dk. exists j. split;[lia|exact (conj Hold Dk)]. }
 enough (Ek:j=S k) by (split;[exact (K1 Ek)|change (S j=S(S k));lia]). destruct (Nat.eq_dec j (S k)) as [->|NE];[reflexivity|].
 pose proof (WbRobRetained.prefix _ _ _ _ (S(S k)) U ltac:(lia)) as P0.
 pose proof (DutEdge.previous _ _ _ _ P0) as Pprev.
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ Pprev) as [RE|[Kpos RE]].
 { pose proof (V (S k) ltac:(lia)) as Live.
   destruct (DutInput.at_edge _ _ _ _ Pprev) as [d0 [H0 [X0 Y0]]].
   unfold flag,word in Live. rewrite (proj2 (Retire.reset_path _ _ false H0 (eq_trans (X0 _ _ _ Retire.reset_row) (proj2 RE)))) in Live. discriminate. }
 destruct (PrfEdge.running _ _ _ _ P0 RE) as (d0&x0&H0&_&R2&_).
 pose proof (proj1 (StqFastTypeQBHeldPush0.step _ _ H0 R2 (proj1 (clear _ _ H0 (proj1 (maintained _ _ _ _ Pprev Kpos)))))) as T0.
 pose proof (proj2 (StqFastTypeQBHeldFeedback.high _ _ H0 (ReadZero.L 52743 378 21) (ReadZero.L 52738 296 92) (ReadZero.L 52742 365 111)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) (proj2 (proj1 (proj2 Hold) (S k) ltac:(lia))))) as Z0.
 change (flag (fst(s(S k))) 52742=true) in Z0.
 rewrite (ReadRoute.bit_value _ _ _ _ (ArbKill.invert _ _ H0 52742 365 111 56685 _ ltac:(vm_compute;reflexivity)
     (tap_bit _ _ H0 56685 360 451 ltac:(vm_compute;auto)))),T0 in Z0. discriminate.
Qed.
End M0.
Module M2.
Import StqFastTypeQBHeldMul2 StqFastTypeQBHeldDrain2 ExMulInsert.
Lemma trace init env s j :
 DutTrace.legal init env s j -> (0<j)%nat -> StqFastTypeQBHeldSlow.slow (fst(s j)) 2 ->
 picked s j 2.
Proof.
 intros L J D. change (flag (fst(s j)) 56756=true) in D.
 pose proof (proj1 (maintained _ _ _ _ L J)) as G.
 destruct (Frame.at_edge _ _ _ _ L) as [e E].
 destruct (StqFastTypeQBHeldMulRoute2.packet _ _ E G D) as [X Y].
 pose proof (proj2 (clear _ _ E G) D) as M.
 destruct j as [|j];[lia|]. pose proof (DutEdge.previous _ _ _ _ L) as U.
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ U) as [N|[B N]].
 { pose proof (StqFastTypeQBHeldFirst.reset _ _ _ _ _ L N ExMulReady.table2) as Z.
   change (word (fst(s(S j))) 236957=0) in Z. congruence. }
 pose proof (PrfEdge.running _ _ _ _ L N) as T.
 pose proof T as (d&h&H&_&R&Q&P).
 pose proof (proj1 (clear _ _ H (proj1 (maintained _ _ _ _ U B)))) as K.
 destruct (StqFastTypeQBHeldPush2.step _ _ H R K) as [_ W].
 pose proof ExMulReady.table2 as (_&_&_&C&_).
 pose proof (Capture.capture _ _ _ Q P _ _ _ C) as F.
 change (word (fst(s(S j))) 236957=word (fst(s j)) 324039) in F.
 rewrite F,W in M. destruct (flag (fst(s j)) 56765) eqn:A;[|discriminate].
 pose proof (proj1 (StqFastTypeQBHeldFeedback.high _ _ H (ReadZero.L 56765 325 115) (ReadZero.L 52825 296 97) (ReadZero.L 56764 322 696)
     ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A)) as I.
 pose proof (ExMulAccept.push0 _ _ H ExMulAccept.p2 (or_intror eq_refl) ExMulAccept.valid2 A K) as W0.
 destruct (StqFastTypeQBHeldMulFf.emit _ _ slot20 236781 236764 H valid20 W0 ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as [R0 R1].
 pose proof (StqFastTypeQBHeldMulFf.sample _ _ (ReadZero.L 324038 381 583) (ReadZero.L 56783 380 150) (ReadZero.L 56796 380 151) (ReadZero.L 236951 849 979)
    T ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate)) as U0.
 pose proof (proj1 (proj2 (ExMulCapture.p2 _ _ T))) as U1.
 destruct (launch2 _ _ _ _ U B I) as (k&Z&EM&D0&D1&V&Fire&Hold).
 refine (NpcDeepLdIqLong.link s (S j) 2 k j ltac:(lia) EM (eq_trans X (eq_trans U0 (eq_trans R0 D0)))
   (eq_trans Y (eq_trans U1 (eq_trans R1 D1))) V _ _).
 intros q O0. replace q with j by lia. exact (WbRobCommit.running _ _ _ _ U N).
split;[exact Fire|]. assert (K1:j=S k -> front s (S j) 2 k).
 { intros Dk. exists j. split;[lia|exact (conj Hold Dk)]. }
 enough (Ek:j=S k) by (split;[exact (K1 Ek)|change (S j=S(S k));lia]). destruct (Nat.eq_dec j (S k)) as [->|NE];[reflexivity|].
 pose proof (WbRobRetained.prefix _ _ _ _ (S(S k)) U ltac:(lia)) as P0.
 pose proof (DutEdge.previous _ _ _ _ P0) as Pprev.
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ Pprev) as [RE|[Kpos RE]].
 { pose proof (V (S k) ltac:(lia)) as Live.
   destruct (DutInput.at_edge _ _ _ _ Pprev) as [d0 [H0 [X0 Y0]]].
   unfold flag,word in Live. rewrite (proj2 (Retire.reset_path _ _ false H0 (eq_trans (X0 _ _ _ Retire.reset_row) (proj2 RE)))) in Live. discriminate. }
 destruct (PrfEdge.running _ _ _ _ P0 RE) as (d0&x0&H0&_&R2&_).
 pose proof (proj1 (StqFastTypeQBHeldPush2.step _ _ H0 R2 (proj1 (clear _ _ H0 (proj1 (maintained _ _ _ _ Pprev Kpos)))))) as T0.
 pose proof (proj2 (StqFastTypeQBHeldFeedback.high _ _ H0 (ReadZero.L 52830 378 26) (ReadZero.L 52825 296 97) (ReadZero.L 52829 365 119)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) (proj2 (proj1 (proj2 Hold) (S k) ltac:(lia))))) as Z0.
 change (flag (fst(s(S k))) 52829=true) in Z0.
 rewrite (ReadRoute.bit_value _ _ _ _ (ArbKill.invert _ _ H0 52829 365 119 56767 _ ltac:(vm_compute;reflexivity)
     (tap_bit _ _ H0 56767 360 456 ltac:(vm_compute;auto)))),T0 in Z0. discriminate.
Qed.
End M2.
End NpcDeepLdIqProduct.
