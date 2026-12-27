From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import ReadZero.

From Huma Require Import HumaDutCsrPathRowLaunch.

From Huma Require Import HumaDutStqFastTypeQBWakePlans.
From Huma Require Import HumaDutStqFastTypeQBHeldDecode.
From Huma Require Import HumaDutStqFastTypeQBWakeClass HumaDutStqFastTypeQBHeldBlock0 HumaDutStqFastTypeQBHeldBlock1 HumaDutStqFastTypeQBHeldBlock2 HumaDutStqFastTypeQBHeldBlock3 HumaDutStqFastTypeQBDMask HumaDutWbRobMask.
Module StqFastTypeQBWakeChoice.
Import StqFastTypeQBWakeClass StqFastTypeQBHeldDecode StqFastTypeQBWakePlans StqFastTypeQBDMask.
Definition c4:=[(L 16940 473 63);(L 16941 473 64);(L 16942 473 65);(L 16943 473 66);(L 16944 473 67);(L 16945 473 68);(L 16946 473 69);(L 16947 473 70);(L 16948 473 71);(L 16949 473 72);(L 16950 473 73);(L 16951 473 74);(L 16952 473 75);(L 16953 473 76);(L 16954 473 77);(L 16955 473 78);(L 16956 473 79)].
Definition c5:=[(L 17095 485 390);(L 17096 485 391);(L 17097 485 392);(L 17098 485 393);(L 17099 485 394);(L 17100 485 395);(L 17101 485 396);(L 17102 485 397);(L 17103 485 398);(L 17104 485 399);(L 17105 485 400);(L 17107 485 401);(L 17108 485 402);(L 17109 485 403);(L 17110 485 404);(L 17111 485 405);(L 17112 485 406)].
Definition cmps l:=nth l [StqFastTypeQBHeldBlock0.comparisons;StqFastTypeQBHeldBlock1.comparisons;StqFastTypeQBHeldBlock2.comparisons;StqFastTypeQBHeldBlock3.comparisons;c4;c5] [].
Definition ps:=[473;485]%nat.
Definition check f l:=forallb (fun i=>drives_b f (pin (cmps l) i) 1 (compare (port l) (Z.of_nat i))) (seq 0 17).
Lemma cert:let f:=WbRobMask.cache ps in check f 4%nat && check f 5%nat=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked l:(l<6)%nat -> choices (port l) (cmps l).
Proof.
 intro I. destruct l as [|[|[|[|l]]]].
 - exact StqFastTypeQBHeldBlock0.checked.
 - exact StqFastTypeQBHeldBlock1.checked.
 - exact StqFastTypeQBHeldBlock2.checked.
 - exact StqFastTypeQBHeldBlock3.checked.
 - assert (P:check (WbRobMask.cache ps) (S(S(S(S l))))=true).
   { destruct (andb_prop _ _ cert) as [X Y]. destruct l as [|[|l]];[exact X|exact Y|lia]. }
   intros i N. apply drives_ok with (ps:=ps). unfold check in P. exact (proj1 (forallb_forall _ _) P i ltac:(apply in_seq;lia)).
Qed.
Lemma pins l : (l<6)%nat ->
 drives (checkbits l) 17 (VExprBinOp VBinBAnd (op (allowed_ l)) (vector (cmps l))) /\
 drives (CsrPathRowLaunch.avail (CsrPathRowLaunch.lane l)) 1 (VExprUniOp VUniOr (op (checkbits l))).
Proof. intro I. do 6 (destruct l;[vm_compute;repeat split|]);lia. Qed.
End StqFastTypeQBWakeChoice.
