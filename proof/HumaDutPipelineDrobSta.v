From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect.
Import Frame NativeStore Select.

From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStq.
Import Stq.

From Huma Require Import HumaDutStqUpdate HumaDutStqWrite.
Import StqUpdate StqWrite.
From Huma Require Import HumaDutStqStaTrRows.
Import StqStaTrRows LoadLogic.
From Huma Require Import HumaDutWbRobMask HumaDutStqFastTypeQBPayloadPins HumaDutStqFastTypeQPendingCheck HumaDutStqFastTypeQBPayloadFault HumaDutStqStaTrMux.
From Huma Require Import HumaDutGuard.
From Huma Require Import HumaDutTrace HumaDutStqStaBare HumaDutStqStaResult HumaDutStqStaMode
 HumaDutReadRoute HumaDutStqFastTypeQBSingleMiss HumaDutBus HumaDutLoadAddress.
From Huma Require Import HumaDutNpcDeepStaTlbPeek HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbCompete
 HumaDutNpcDeepStaTlbPins HumaDutStqFastTypeQBTarget HumaDutStqFastTypeQIdentity HumaDutCsrIrq HumaDutReadZero.
Module PipelineDrobSta.
Import Bus StqFastTypeQBPayloadFault StqFastTypeQBPayloadPins.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Lemma clear_port r:well r -> flag_of st (StqStaTrRows.fault r)=false ->
 cut (StqStaTrMux.packed st r) 33 1=0.
Proof.
 intros Well Clear.
 unfold StqStaTrMux.packed. rewrite cut_split by lia. cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont].
 rewrite cut_split by lia. cbn [Z.ltb]. rewrite cut_zero by lia.
 unfold flag_of,flag in Clear. apply Z.eqb_neq in Clear.
 destruct (full _ _ H _ 1 ltac:(lia) (proj1 (proj2 Well))) as [L _].
 change (0<=word st (id (StqStaTrRows.fault r))<2) in L. change (word st (id (StqStaTrRows.fault r)) mod 2=0). rewrite Z.mod_small by exact L. lia.
Qed.
Import StqStaTrMux.
Local Opaque StqUpdate.all tab port_at gates.
Lemma zero q:0<=q<64 ->
 (forall i,(i<3)%nat -> NpcDeepStaTlbCompete.match_row st q i=true ->
 flag st (ReadZero.id (NpcDeepStaTlbOwner.fault i))=false) -> miss st q=false.
Proof.
 intros Q Safe. set (u:=port_at q). set (t:=gates q).
  destruct (StqStaTrRows.valid _ Q) as (X & Y & Z & K & L & V & P & M & N & R).
  fold t u in X,Y,Z,K,L,V,P,M,N,R.
  pose proof (StqWrite.flagbit _ _ H _ X) as A.
  pose proof (StqWrite.flagbit _ _ H _ Y) as B.
  pose proof (StqWrite.flagbit _ _ H _ Z) as C.
  destruct StqStaTrRows.ok as [S0 [S1 S2]].
  assert (O : G 35 (RV.lit 35 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ P ltac:(lia) A (read_reply _ _ H _ S0) O) as W0.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) B (read_reply _ _ H _ S1) W0) as W1.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ N ltac:(lia) C (read_reply _ _ H _ S2) W1) as W2.
  pose proof (result _ _ H _ _ _ _ N (proj2 W2)) as D0.
  assert (O1:G 1 (RV.lit 1 0) 0) by (split;[lia|reflexivity]).
  assert (T:G 1 (RV.lit 1 1) 1) by (split;[lia|reflexivity]).
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ K ltac:(lia) A T O1) as V0.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ L ltac:(lia) B T V0) as V1.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ V ltac:(lia) C T V1) as V2.
  destruct (StqUpdate.valid _ Q) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P35 & _).
  assert (J:G 1 (ref (v2 t)) (Z.b2z (flag_of st (h2 t) || flag_of st (h1 t) || flag_of st (h0 t)))).
  { destruct (flag_of st (h2 t)),(flag_of st (h1 t)),(flag_of st (h0 t));exact V2. }
 assert (F0:flag_of st (h0 t)=true -> cut (packed st r0) 33 1=0) by (intro Z0;exact (clear_port _ S0 (Safe 0%nat ltac:(lia) Z0))).
 assert (F1:flag_of st (h1 t)=true -> cut (packed st r1) 33 1=0) by (intro Z0;exact (clear_port _ S1 (Safe 1%nat ltac:(lia) Z0))).
 assert (F2:flag_of st (h2 t)=true -> cut (packed st r2) 33 1=0) by (intro Z0;exact (clear_port _ S2 (Safe 2%nat ltac:(lia) Z0))).
 unfold miss. rewrite (StqFastTypeQBSingleMiss.enabled _ _ H _ _ _ _ (StqFastTypeQBSingleMiss.pin _ Q) P35 J).
 unfold grab. fold u. rewrite D0.
 destruct (flag_of st (h2 t)),(flag_of st (h1 t)),(flag_of st (h0 t));cbn [orb andb];
    try rewrite F0 by reflexivity;try rewrite F1 by reflexivity;try rewrite F2 by reflexivity;reflexivity.
Qed.
End Run.
Theorem quiet init env s k q:DutTrace.legal init env s k -> 0<=q<64 ->
 NpcDeepStaTlbOwner.avoids (fst(s k)) (StqFastTypeQIdentity.stored (fst(s k)) q) NpcDeepStaTlbPins.lanes ->
 miss (fst(s k)) q=false.
Proof.
 intros L Q A. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 refine (zero _ _ H _ Q _). intros i I V. apply not_true_iff_false. intro F.
 pose proof (proj2 (proj1 (NpcDeepStaTlbCompete.decoder _ _ (NpcDeepStaTlbCompete.port i) _ H Q
   ltac:(destruct i as [|[|[|i]]];[now left|now right;left|now right;right|lia])) V)) as R.
 assert (W:ReadZero.atwidth (NpcDeepStaTlbOwner.ok i) 1 /\ ReadZero.atwidth (NpcDeepStaTlbOwner.fault i) 1).
 { destruct i as [|[|[|i]]];[| | |lia];vm_compute;auto. }
 pose proof (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _
   (NpcDeepStaTlbOwner.connected _ I) (tap_bit _ _ H _ _ _ (proj1 W)) (tap_bit _ _ H _ _ _ (proj2 W)))) as G.
 rewrite F,orb_true_r in G.
 apply (A (NpcDeepStaTlbOwner.lane_at i) ltac:(unfold NpcDeepStaTlbOwner.lane_at;apply nth_In;change (2-i<7)%nat;lia) G).
 rewrite (NpcDeepStaTlbPeek.tag _ _ _ _ _ L I).
 assert (R0:word (fst(s k)) (Stq.id (NpcDeepStaTlbPeek.slot i))=q) by (destruct i as [|[|[|i]]];[exact R|exact R|exact R|lia]).
 rewrite R0. reflexivity.
Qed.
End PipelineDrobSta.
