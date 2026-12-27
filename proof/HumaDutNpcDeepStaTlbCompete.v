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

Import Bus.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutWbRobMask HumaDutReadRoute.
From Huma Require Import HumaDutStq.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutStqUpdate.
Import Stq StqWrite.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqDataMatch HumaDutStqDataHit.
From Huma Require Import HumaDutStqDataRows.

From Huma Require Import HumaDutStqStaTrRows.
From Huma Require Import HumaDutStqDataMatch HumaDutStqDataHit HumaDutStqFastTypeQBPayloadPins.
From Huma Require Import HumaDutStqFastTypeQBTarget HumaDutStqStaBare HumaDutStqStaRequest
 HumaDutStqStaResult HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbPins
 HumaDutNpcDeepStaTlbLane HumaDutNpcDeepLdIqLsuSticky HumaDutReadZero HumaDutLoadCore.
Module NpcDeepStaTlbCompete.
Import StqStaTrRows StqUpdate StqFastTypeQBTarget.
Lemma decoder d st p q : observed d st -> 0<=q<64 -> (p=p0 \/ p=p1 \/ p=p2) ->
 flag_of st (hit p (gates q))=true <->
 flag_of st (enabled p)=true /\ word st (id (address p))=q.
Proof.
 intros H Q P. destruct (rows _ _ Q P) as [A B].
 assert (C:valid_p p) by (destruct P as [-> | [-> | -> ]];pose proof pins;tauto).
 destruct C as [S T]. pose proof (StqDataHit.slot_eq _ _ H (unit p) q _ Q S A) as G.
 pose proof (ReadRoute.bit_value _ _ _ _ (Stq.conjunction _ _ H _ _ _ _ _ B
    (flagbit _ _ H _ T) G)) as W.
 change (flag_of st (hit p (gates q))=(flag_of st (enabled p) && (word st (id (address p)) =? q))) in W.
 now rewrite W,andb_true_iff,Z.eqb_eq.
Qed.

Import StqStaBare.
Definition extra t r:= at_pin r 1 /\ conj_gate (fault (resp t)) (ok_hit t) r.
Lemma tags:extra t0 (Pin 96047 801 380) /\ extra t1 (Pin 96063 805 136) /\ extra t2 (Pin 96080 807 374).
Proof. vm_compute;repeat constructor. Qed.
Lemma response d st t r : observed d st -> cert t -> extra t r ->
 flag_of st (success (resp t))=true \/ flag_of st (fault (resp t))=true ->
 flag_of st (req_ok t)=true.
Proof.
 intros H (A&B&C&D&F&G&X&Y&Z&U&V) [P E] S.
 pose proof (conjunction _ _ H _ _ _ _ _ Y (flagbit _ _ H _ A) (flagbit _ _ H _ C)) as W.
 pose proof (conjunction _ _ H _ _ _ _ _ Z (flagbit _ _ H _ D) W) as Q.
 destruct S as [S|S].
 - pose proof (ReadRoute.bit_value _ _ _ _ (conjunction _ _ H _ _ _ _ _ U Q (flagbit _ _ H _ B))) as M.
   unfold flag_of in S. rewrite M in S. now destruct (flag_of st (req_ok t)).
 - pose proof (ReadRoute.bit_value _ _ _ _ (conjunction _ _ H _ _ _ _ _ E Q (flagbit _ _ H _ P))) as M.
   unfold flag_of in S. rewrite M in S. now destruct (flag_of st (req_ok t)).
Qed.
From Huma Require Import HumaDutGuard.
Import ReadZero LoadLogic NpcDeepStaTlbPins NpcDeepStaTlbOwner NpcDeepStaTlbLane.
Definition port (l:nat) := match l with O=>p0|S O=>p1|_=>p2 end.
Definition slot st l := word st (Stq.id (StqFastTypeQBTarget.address (port l))).
Definition request st l :=flag st (id (valid(lane_at l)))=true.
Definition match_row st q l:=flag_of st (StqFastTypeQBTarget.hit (port l) (gates q)).
Lemma contains d st l q: observed d st -> 0<=q<64 -> (l<3)%nat ->
 request st l -> slot st l=q -> match_row st q l=true.
Proof.
 intros H Q N V T. unfold match_row. apply (proj2 (decoder _ _ (port l) _ H Q ltac:(destruct l as [|[|[|l]]];[now left|now right;left|now right;right|lia]))).
 split;[|exact T].
 destruct StqStaTrRows.ok as [(A&B&_) [(C&D&_) (E&F&_)]].
 assert (T':atwidth (NpcDeepStaTlbOwner.ok l) 1 /\ atwidth (NpcDeepStaTlbOwner.fault l) 1).
 { destruct l as [|[|[|l]]];[exact (conj A B)|exact (conj C D)|exact (conj E F)|lia]. }
 pose proof (NpcDeepLdIqLsuSticky.logical_or _ _ _ _ _ _ _ H (NpcDeepStaTlbOwner.connected _ N)
 (tap_bit _ _ H _ _ _ (proj1 T')) (tap_bit _ _ H _ _ _ (proj2 T'))) as G.
 unfold request in V. rewrite (ReadRoute.bit_value _ _ _ _ G),orb_true_iff in V.
 destruct StqStaBare.checked as (_&R0&R1&R2). destruct tags as (X&Y&Z).
 destruct l as [|[|[|l]]];[exact (response _ _ _ _ H R0 X V)|exact (response _ _ _ _ H R1 Y V)|exact (response _ _ _ _ H R2 Z V)|lia].
Qed.
Lemma higher d st l q n: observed d st -> 0<=q<64 -> (n<l<3)%nat ->
 StqStaResult.grant st q=Some (path_at n) -> request st l -> slot st l<>q.
Proof.
 intros H Q N Sel V T. pose proof (contains _ _ _ _ H Q (proj2 N) V T) as W.
 unfold StqStaResult.grant in Sel.
 destruct l as [|[|[|l]]];[lia| | |lia].
 - change (flag_of st (h1 (gates q))=true) in W. rewrite W in Sel.
   replace n with 0%nat in Sel by lia. destruct (flag_of st (h2 (gates q)));discriminate.
 - change (flag_of st (h2 (gates q))=true) in W. rewrite W in Sel.
   destruct n as [|[|n]];[discriminate|discriminate|lia].
Qed.
End NpcDeepStaTlbCompete.
