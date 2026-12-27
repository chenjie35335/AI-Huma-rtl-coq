From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert HumaDutSqNextAlloc.
Import SqNextCert SqNextAlloc.
From Huma Require Import HumaDutSqNextValid HumaDutSqNextFields HumaDutRetire.
Import SqNextValid.
From Huma Require Import HumaDutSqNextWaves.
Import SqNextWaves.
From Huma Require Import HumaDutSqNextWaveCert.
Import SqNextWaveCert.
From Huma Require Import HumaDutSqNextWave HumaDutSqNextMonitors HumaDutPc.
Import SqNextWave SqNextSensors.
Module SqNextSignals.
Definition code st v := flag st (fst v) && flag st (snd v).
Definition field_bit st r o := grab st (packet r) o 1 =? 1.
Definition violator st r := flag_of st (issued r) && flag_of st (grant r) && field_bit st r 7 && field_bit st r 8.
Definition rob_tag st r := grab st (packet r) 178 7.
Definition matches_tag st n r := violator st r && (rob_tag st r =? Z.of_nat n).
Definition collision st n := existsb (matches_tag st n) ports.
Lemma compressed st xs : hit st xs = existsb (code st) (normalize xs).
Proof.
 induction xs as [|x xs IH];[reflexivity|]. unfold hit,normalize in *.
 cbn [existsb flat_map]. rewrite IH. unfold alert,pick_one. destruct (source x);reflexivity.
Qed.
Lemma lookup_list {A} (f:A->Prop) xs a :
 fold_right (fun x P => f x /\ P) True xs -> In a xs -> f a.
Proof.
 induction xs;[intros _ E;contradiction|]. intros [X Y] [E|I];[now subst|now apply IHxs].
Qed.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Local Notation E := (ev d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma compare t g a :
 at_pin g 7 -> 0<=a<128 -> drives t 1 (test g a) -> B (id t) (word st (id g) =? a).
Proof.
 intros T A D. destruct (PhysicalPc.get d st H _ _ _ _ T) as [X V].
 set (x:=word st (id g)) in *. change (0<=a<2^7) in A.
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold test. destruct (a =? 0) eqn:Q.
 - apply Z.eqb_eq in Q. subst a.
   unfold ev,ref,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in V. rewrite V.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (x mod 2^7 =? 0)))) =
     value 1 (Z.b2z (x =? 0))).
   rewrite (Z.mod_small _ _ X). destruct (_ =? _);reflexivity.
 - unfold ev,ref,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in V. rewrite V.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (x mod 2^7 =? a mod 2^7)))) =
     value 1 (Z.b2z (x =? a))).
   rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ A). destruct (x =? a);reflexivity.
Qed.
Lemma sensor_bit r o : 0<=o<185 -> at_pin (packet r) 185 ->
 E (slice (packet r) 185 o 1) = value 1 (Z.b2z (field_bit st r o)).
Proof.
 intros O P. apply (RobFlags.bit_at d st H  (read_field (packet r) 185 o)).
 split;[exact P|]. cbn [offset Bus.size read_field]. lia.
Qed.
Lemma result_bit p e x : drives p 1 e -> B (id p) x -> flag st (id p) = x.
Proof.
 intros T V. unfold flag. rewrite (Stq.result d st H _ _ _ _ T V). destruct x;reflexivity.
Qed.
Lemma resolve n r g t : (n<128)%nat -> layout r -> phase cache n (r,(g,t)) ->
 code st (bundle (r,(g,t))) = matches_tag st n r.
Proof.
 intros N (I & W & P & F & T & D & A & R) [J K].
 unfold route_eq in J,K. rewrite cached in J,K. cbn [fst snd] in J,K.
 pose proof (StqWrite.flagbit d st H _ I) as X.
 pose proof (StqWrite.flagbit d st H _ W) as Y.
 pose proof (compare _ _ (Z.of_nat n) T ltac:(lia) K) as C.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ J X C) as Q.
 assert (Z:B (id (warn r)) (field_bit st r 7 && field_bit st r 8)).
 { apply (compute _ _ H _ _ _ _ _ _ D).
   pose proof (sensor_bit r 7 ltac:(lia) P) as L.
   pose proof (sensor_bit r 8 ltac:(lia) P) as M.
   unfold ev,RV.resize,RV.cast in L,M |- *. cbn [evalExpr sfbits]. rewrite L,M.
   destruct (field_bit st r 7),(field_bit st r 8);reflexivity. }
 assert (U:G 1 (ref (warn r)) (Z.b2z (field_bit st r 7 && field_bit st r 8))).
 { split;[destruct (field_bit _ _ _ && _);cbn;lia|exact Z]. }
 pose proof (mux d st H _ _ _ _ _ _ _ _ _ 0 A ltac:(lia) Y U
    (conj (A:=0<=0<2^1) ltac:(lia) eq_refl)) as M.
 pose proof (fragment d st H _ 185 178 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) P) as G1.
 pose proof (StqWrite.full d st H _ 7 ltac:(lia) F) as G0.
 pose proof (mux d st H _ _ _ _ _ _ _ _ _ _ R ltac:(lia) Y G1 G0) as V.
 unfold bundle,code,matches_tag,rob_tag,violator. cbn [fst snd].
 rewrite (result_bit _ _ _ J Q).
 unfold flag at 1. rewrite (Stq.result d st H _ _ _ _ A (proj2 M)),
   (Stq.result d st H _ _ _ _ R (proj2 V)).
 destruct (flag_of st (issued r)),(flag_of st (grant r)),(field_bit st r 7),(field_bit st r 8);
   cbn [andb];try reflexivity;try rewrite andb_false_r;try rewrite andb_true_r;reflexivity.
Qed.
End Circuit.
End SqNextSignals.
