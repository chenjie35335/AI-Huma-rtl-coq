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
From Huma Require Import HumaDutWalkPorts HumaDutWalkBank0 HumaDutWalkBank1 HumaDutWalkBank2.
Import WalkPorts.
Module WalkTrace.
Definition contract st i :=
  (flag st 100163 = true -> source st i p0v = 1 /\ source st i p0a = word st 100166) /\
  (flag st 100179 = true -> source st i p1v = 1 /\ source st i p1a = word st 100188) /\
  (flag st 100193 = true -> source st i p2v = 1 /\ source st i p2a = word st 100207) /\
  (flag st 100216 = true -> source st i p3v = 1 /\ source st i p3a = word st 100226) /\
  source st i pav = word st 100065 /\ (flag st 100065 = true -> source st i paa = word st 100039).
Theorem check start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in let i := Slots.slot (env k) in
  contract st i -> forall n, (2<=n<=11)%nat -> passes st n.
Proof.
  intros L st i (C0 & C1 & C2 & C3 & P & C4) n N.
  destruct (at_edge _ _ _ _ L) as [d H]. destruct (Slots.on_trace _ _ _ _ L) as [_ S].
  destruct n as [|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]];try lia.
  - constructor;[|constructor]. intro G.
    pose proof (S _ p0v_checked) as V. unfold selected in V. fold st i in V.
    rewrite (proj1 (C0 (require _ _ H 362350 4 829 877 334329 829 303 102891 828 894 206642 828 783 100163
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G))) in V.
    exact (port _ _ H 5 104223 362351 ltac:(vm_compute;reflexivity)
      (read_at _ _ H 104223 1 105 99 _ ltac:(vm_compute;auto) V)).
  - constructor;[|constructor]. intro G.
    exact (match32 _ _ H 829 300 102910 7 362353 104252 100166 105 100 828 891 _
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) (S _ p0a_checked) (proj2 (C0 (require _ _ H 362352 6 829 877 334329 829 303 102891 828 894 206642 828 783 100163
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G)))).
  - constructor;[|constructor]. intro G.
    pose proof (S _ p1v_checked) as V. unfold selected in V. fold st i in V.
    rewrite (proj1 (C1 (require _ _ H 362354 8 830 351 334328 829 876 102922 829 301 206649 828 892 100179
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G))) in V.
    exact (port _ _ H 9 104293 362355 ltac:(vm_compute;reflexivity)
      (read_at _ _ H 104293 1 105 102 _ ltac:(vm_compute;auto) V)).
  - constructor;[|constructor]. intro G.
    exact (match32 _ _ H 829 302 102938 11 362357 104318 100188 105 103 828 893 _
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) (S _ p1a_checked) (proj2 (C1 (require _ _ H 362356 10 830 351 334328 829 876 102922 829 301 206649 828 892 100179
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G)))).
  - constructor;[|constructor]. intro G.
    pose proof (S _ p2v_checked) as V. unfold selected in V. fold st i in V.
    rewrite (proj1 (C2 (require _ _ H 362358 12 168 202 334327 163 180 102942 162 50 206663 161 50 100193
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G))) in V.
    exact (port _ _ H 13 104408 362359 ltac:(vm_compute;reflexivity)
      (read_at _ _ H 104408 1 105 105 _ ltac:(vm_compute;auto) V)).
  - constructor;[|constructor]. intro G.
    exact (match32 _ _ H 162 51 102947 15 362361 104436 100207 105 106 161 51 _
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) (S _ p2a_checked) (proj2 (C2 (require _ _ H 362360 14 168 202 334327 163 180 102942 162 50 206663 161 50 100193
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G)))).
  - constructor;[|constructor]. intro G.
    pose proof (S _ p3v_checked) as V. unfold selected in V. fold st i in V.
    rewrite (proj1 (C3 (require _ _ H 362362 16 168 203 334326 163 181 102966 162 52 206667 161 52 100216
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G))) in V.
    exact (port _ _ H 17 104473 362363 ltac:(vm_compute;reflexivity)
      (read_at _ _ H 104473 1 105 108 _ ltac:(vm_compute;auto) V)).
  - constructor;[|constructor]. intro G.
    exact (match32 _ _ H 162 53 102979 19 362365 104495 100226 105 109 161 53 _
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) (S _ p3a_checked) (proj2 (C3 (require _ _ H 362364 18 168 203 334326 163 181 102966 162 52 206667 161 52 100216
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G)))).
  - constructor;[|constructor]. intro G.
    pose proof (S _ pav_checked) as V. unfold selected in V. fold st i in V. rewrite P in V.
    destruct (typed _ _ H 167 88 100065 1 ltac:(vm_compute;auto)) as [D [x [_ E]]].
    unfold word in V. fold st in E. rewrite E in V.
    apply (Parcels.report _ _ 190 101 102996 21 362367 (test (node 104544) (node 100065))
      H ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)).
    exists (bits 1 x),(bits 1 x). exact (conj (read_at _ _ H 104544 1 105 111 _ ltac:(vm_compute;auto) V) (conj (eq_trans D E) eq_refl)).
  - constructor;[|constructor]. intro G.
    exact (match32 _ _ H 191 84 103000 23 362369 104556 100039 105 112 190 107 _
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) (S _ paa_checked) (C4 (require _ _ H 362368 22 193 301 334324 191 79 102998 190 102 102997 167 88 100065
      ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G))).
Qed.
End WalkTrace.
Print Assumptions WalkTrace.check.
