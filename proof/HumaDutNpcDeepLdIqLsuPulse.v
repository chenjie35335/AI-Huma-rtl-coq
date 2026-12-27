From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutNpcDeepLdDeferPort.
From Huma Require Import HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadReplay HumaDutExLoadFinal
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerRead HumaDutStqWrite HumaDutReadZero
 HumaDutStq.
From Huma Require Import HumaDutGuard.
From Huma Require Import HumaDutNpcDeepLdDeferPort HumaDutNpcDeepLdIqLsuGate HumaDutLdOwnerClass HumaDutReadRoute HumaDutWbRobLanes.
Module NpcDeepLdIqLsuPulse.
Import Stq StqWrite SqNextSensors SqNextSignals NpcDeepLdDeferPort.
Lemma permitted d st s r : observed d st -> In s ports -> certified s r ->
 flag_of st (grant s)=true -> field_bit st s 7=true -> flag_of st (drop r)=false.
Proof.
 intros H I T G S. destruct (proj1 (Forall_forall _ _) ports_ok _ I) as (_&W&Q&_).
 destruct T as (P&Y&N&D&B&C&E&F&J&K&L&M).
 pose proof (Stq.neg d st H _ _ _ M (sensor_bit d st H s 7 ltac:(lia) Q)) as X.
 pose proof (LdOwnerClass.both d st H _ _ _ _ _ F X (sensor_bit d st H s 9 ltac:(lia) Q)) as U.
 pose proof (Stq.conjunction d st H _ _ _ _ _ E U
    (Stq.neg d st H _ _ _ L (sensor_bit d st H s 68 ltac:(lia) Q))) as V.
 pose proof (Stq.conjunction d st H _ _ _ _ _ C V
    (Stq.neg d st H _ _ _ K (sensor_bit d st H s 69 ltac:(lia) Q))) as R.
 pose proof (Stq.conjunction d st H _ _ _ _ _ B R
    (Stq.neg d st H _ _ _ J (sensor_bit d st H s 67 ltac:(lia) Q))) as O.
 change (PhysicalGuard.read d st (id (held r)) (delay st s)) in O.
 pose proof (StqWrite.flagbit _ _ H _ W) as GA. rewrite G in GA.
 unfold delay in O. rewrite S in O.
 assert (H1:PhysicalGuard.read d st (id (drop r)) false).
 { exact (proj2 (mux d st H _ _ _ _ _ _ _ true 0 0 D ltac:(lia) GA (conj (A:=0<=0<2^1) ltac:(lia) O) (conj (A:=0<=0<2^1) ltac:(lia) eq_refl))). }
 exact (ReadRoute.bit_value _ _ _ _ H1).
Qed.
Import ExLoadMux NpcDeepLdIqLsuGate.
Definition pairing (pair:channel * ExLoadReplay.origin) :=
 let ' (c,e):=pair in exists r t l, In r ports /\
 ReadZero.id (ld c)=id (SqNextSensors.grant r) /\ LdOwnerRead.linked r e /\
 NpcDeepLdDeferPort.certified r t /\ id (drop t)=ReadZero.id (defer c) /\
 ReadZero.id (WbRobLanes.pulse l)=id (issued r) /\ wired c l.
Lemma peel {A B} (f:A->B->Prop) a b xs ys : Forall2 f (a::xs) (b::ys) -> f a b /\ Forall2 f xs ys.
Proof. intros T. inversion T;auto. Qed.
Lemma fit c e r t l: NpcDeepLdDeferPort.certified r t -> wired c l -> In r ports ->
 ReadZero.id (ld c)=id (SqNextSensors.grant r) -> LdOwnerRead.linked r e ->
 id (drop t)=ReadZero.id (defer c) ->
 ReadZero.id (WbRobLanes.pulse l)=id (issued r) ->
 pairing (c,e).
Proof. intros C P I G T D Y. exists r,t,l. exact (conj I (conj G (conj T (conj C (conj D (conj Y P)))))). Qed.
Lemma wires : Forall pairing (List.combine ExLoadPaths.channels ExLoadFinal.sources).
Proof.
 pose proof NpcDeepLdDeferPort.checked as C. pose proof pins as P.
 cbn [ports plans] in C. cbn [ExLoadPaths.channels WbRobLanes.lanes rev app] in P.
 apply Forall_cons;[eapply (fit _ _ _ _ _ (proj1 (peel _ _ _ _ _ C)) (proj1 (peel _ _ _ _ _ P)));[left;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity]|].
 apply Forall_cons;[eapply (fit _ _ _ _ _ (proj1 (peel _ _ _ _ _ (proj2 (peel _ _ _ _ _ C)))) (proj1 (peel _ _ _ _ _ (proj2 (peel _ _ _ _ _ P)))));[right;left;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity]|].
 apply Forall_cons;[eapply (fit _ _ _ _ _ (proj1 (peel _ _ _ _ _ (proj2 (peel _ _ _ _ _ (proj2 (peel _ _ _ _ _ C)))))) (proj1 (peel _ _ _ _ _ (proj2 (peel _ _ _ _ _ (proj2 (peel _ _ _ _ _ P)))))));[right;right;left;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity]|].
 apply Forall_cons;[eapply (fit _ _ _ _ _ (proj1 (peel _ _ _ _ _ (proj2 (peel _ _ _ _ _ (proj2 (peel _ _ _ _ _ (proj2 (peel _ _ _ _ _ C)))))))) (proj1 (peel _ _ _ _ _ (proj2 (peel _ _ _ _ _ (proj2 (peel _ _ _ _ _ (proj2 (peel _ _ _ _ _ P)))))))));[right;right;right;left;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity]|].
 constructor.
Qed.
End NpcDeepLdIqLsuPulse.
