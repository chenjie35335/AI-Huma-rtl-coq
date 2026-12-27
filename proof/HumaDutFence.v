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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutLoadCore HumaDutParcels.
Import Bus LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutFenceBank.
Import WalkPorts.
Module FenceTrace.
Definition contract st i :=
  (word st 100111 <> 0 -> word st 104064 = 65535) /\
  (flag st 100127 = true -> source st i fencei = 1) /\
  (flag st 100130 = true -> source st i sfence = 1).
Lemma order d st : observed d st ->
  (word st 100111 <> 0 -> word st 104064 = 65535) ->
  DutTrace.signal st 362371 1 1.
Proof.
  intros H F.
  destruct (typed _ _ H 105 96 104064 16 ltac:(vm_compute;auto)) as [U [x [B X]]].
  destruct (typed _ _ H 250 389 100111 16 ltac:(vm_compute;auto)) as [V [y [C Y]]].
  unfold word in F. rewrite X,Y in F. change (y <> 0 -> x = 65535) in F.
  assert (R : rd d st 206682 = value 16 y).
  { apply (compute _ _ H 206682 16 251 335 (VExprBinOp VBinBAnd (node 104064) (node 100111)) _
      ltac:(vm_compute;reflexivity)).
    apply resize_same; [lia|exact C|]. unfold ev,node. cbn [evalExpr]. unfold rd in U,V. rewrite U,V,X,Y.
    change (value 16 (Z.land ((x mod 2^16) mod 2^16) ((y mod 2^16) mod 2^16)) = value 16 y).
    rewrite !Zmod_mod,(Z.mod_small _ _ B),(Z.mod_small _ _ C).
    destruct (Z.eq_dec y 0) as [->|N];[now rewrite Z.land_0_r|].
    rewrite (F N),Z.land_comm. change (value 16 (Z.land y (Z.ones 16)) = value 16 y).
    now rewrite Z.land_ones, (Z.mod_small _ _ C) by lia. }
  apply (Parcels.report _ _ 266 170 103022 25 362371 (test (node 206682) (node 100111))
    H ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)).
  exists (bits 16 y),(bits 16 y). exact (conj R (conj (eq_trans V Y) eq_refl)).
Qed.
Theorem check start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in let i := Slots.slot (env k) in
  contract st i -> forall n, (12<=n<=16)%nat -> passes st n.
Proof.
  intros L st i (O & P & T) n N.
  destruct (at_edge _ _ _ _ L) as [d H]. destruct (Slots.on_trace _ _ _ _ L) as [_ S].
  assert (A : flag st 100130 = true -> PhysicalGuard.read d st 104150 true).
  { intro B. pose proof (S _ sfence_checked) as V. fold st i in V. unfold selected in V.
    rewrite (T B) in V. exact (read_at _ _ H 104150 1 105 98 _ ltac:(vm_compute;auto) V). }
  assert (n=12%nat \/ n=13%nat \/ n=14%nat \/ n=15%nat \/ n=16%nat)
    as [-> | [-> | [-> | [-> | ->]]]] by lia.
  all: constructor;[intro G|constructor].
  - exact (order _ _ H O).
  - pose proof (gate_neg _ _ H 103037 247 363 100127 _ ltac:(vm_compute;reflexivity)
      (tap_bit _ _ H 100127 246 96 ltac:(vm_compute;auto))) as X.
    pose proof (gate_or _ _ H 103045 250 395 103037 104092 _ _ ltac:(vm_compute;reflexivity)
      X (tap_bit _ _ H 104092 105 97 ltac:(vm_compute;auto))) as R.
    apply (port _ _ H 27 103045 362373 ltac:(vm_compute;reflexivity)).
    fold st in R. destruct (flag st 100127) eqn:E; [|exact R].
    pose proof (S _ fencei_checked) as V. fold st i in V. unfold selected in V.
    rewrite (P eq_refl) in V.
    change (DutTrace.signal st 104092 1 1) in V. unfold flag,word in R. rewrite (proj2 V) in R. exact R.
  - apply (port _ _ H 29 104150 362375 ltac:(vm_compute;reflexivity)).
    apply A. exact (require _ _ H 362374 28 266 177 334323 251 342 103054 250 396 103048 247 364 100130
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G).
  - pose proof (require _ _ H 362376 30 266 178 334322 251 343 103081 250 396 103048 247 364 100130
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G) as V.
    exact (port _ _ H 31 103079 362377 ltac:(vm_compute;reflexivity)
      (gate_or _ _ H 103079 827 403 104150 103071 _ _ ltac:(vm_compute;reflexivity)
        (A V) (tap_bit _ _ H 103071 827 264 ltac:(vm_compute;auto)))).
  - pose proof (require _ _ H 362378 32 266 178 334322 251 343 103081 250 396 103048 247 364 100130
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G) as V.
    exact (port _ _ H 33 103111 362379 ltac:(vm_compute;reflexivity)
      (gate_or _ _ H 103111 827 466 104150 103106 _ _ ltac:(vm_compute;reflexivity)
        (A V) (tap_bit _ _ H 103106 827 328 ltac:(vm_compute;auto)))).
Qed.
End FenceTrace.
Print Assumptions FenceTrace.check.
