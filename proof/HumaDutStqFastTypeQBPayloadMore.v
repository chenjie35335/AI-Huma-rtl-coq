From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutStqArray HumaDutStq HumaDutStqWrite HumaDutStqUpdate
  HumaDutSqNextPins HumaDutResultCheck.
Import Stq StqWrite StqArray.
From Huma Require Import HumaDutWbRobMask HumaDutStqFastTypeQPendingCheck
  HumaDutStqFastTypeQBPayloadPins.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
Module StqFastTypeQBPayloadMore.

Import StqUpdate SqNextPins StqFastTypeQPendingCheck.
Definition both q:=nth (Z.to_nat q) [(Pin 117895 313 839);(Pin 118075 313 841);(Pin 118253 313 843);(Pin 118431 313 845);(Pin 118607 313 847);(Pin 118788 313 849);(Pin 118968 314 0);(Pin 119144 314 2);(Pin 119326 314 4);(Pin 119503 314 6);(Pin 119682 314 8);(Pin 119863 314 10);(Pin 120040 314 12);(Pin 120219 314 14);(Pin 120398 314 16);(Pin 120576 314 18);(Pin 120754 314 20);(Pin 120930 314 22);(Pin 121112 314 24);(Pin 121291 314 26);(Pin 121468 314 28);(Pin 121649 314 30);(Pin 121825 314 32);(Pin 122004 314 34);(Pin 122184 314 36);(Pin 122361 314 38);(Pin 122541 314 40);(Pin 122717 314 42);(Pin 122897 314 44);(Pin 123076 314 46);(Pin 123253 314 48);(Pin 123433 314 50);(Pin 123611 314 52);(Pin 123789 314 54);(Pin 123971 314 56);(Pin 124146 314 58);(Pin 124326 314 60);(Pin 124504 314 62);(Pin 124683 314 64);(Pin 124860 314 66);(Pin 125037 314 68);(Pin 125216 314 70);(Pin 125402 314 72);(Pin 125583 314 74);(Pin 125757 314 76);(Pin 125939 314 78);(Pin 126116 314 80);(Pin 126292 314 82);(Pin 126470 314 84);(Pin 126646 314 86);(Pin 126827 314 88);(Pin 127001 314 90);(Pin 127177 314 92);(Pin 127357 314 94);(Pin 127533 314 96);(Pin 127711 314 98);(Pin 127872 314 100);(Pin 128027 314 102);(Pin 128184 314 104);(Pin 128341 314 106);(Pin 128497 314 108);(Pin 128659 314 110);(Pin 128826 314 112);(Pin 129002 314 114)] (Pin 0 0 0).
Definition none q:=nth (Z.to_nat q) [(Pin 117896 482 667);(Pin 118076 482 668);(Pin 118254 482 669);(Pin 118433 482 670);(Pin 118608 482 671);(Pin 118790 482 672);(Pin 118969 482 673);(Pin 119146 482 674);(Pin 119327 483 0);(Pin 119505 483 1);(Pin 119683 483 2);(Pin 119864 483 3);(Pin 120041 483 4);(Pin 120221 483 5);(Pin 120399 483 6);(Pin 120578 483 7);(Pin 120755 483 8);(Pin 120933 483 9);(Pin 121113 483 10);(Pin 121292 483 11);(Pin 121469 483 12);(Pin 121651 483 13);(Pin 121826 483 14);(Pin 122006 483 15);(Pin 122185 483 16);(Pin 122363 483 17);(Pin 122542 483 18);(Pin 122718 483 19);(Pin 122898 483 20);(Pin 123078 483 21);(Pin 123254 483 22);(Pin 123435 483 23);(Pin 123612 483 24);(Pin 123791 483 25);(Pin 123972 483 26);(Pin 124148 483 27);(Pin 124327 483 28);(Pin 124506 483 29);(Pin 124684 483 30);(Pin 124862 483 31);(Pin 125038 483 32);(Pin 125218 483 33);(Pin 125403 483 34);(Pin 125585 483 35);(Pin 125758 483 36);(Pin 125941 483 37);(Pin 126117 483 38);(Pin 126294 483 39);(Pin 126471 483 40);(Pin 126648 483 41);(Pin 126828 483 42);(Pin 127002 483 43);(Pin 127178 483 44);(Pin 127359 483 45);(Pin 127534 483 46);(Pin 127712 483 47);(Pin 127873 483 48);(Pin 128029 483 49);(Pin 128185 483 50);(Pin 128342 483 51);(Pin 128498 483 52);(Pin 128660 483 53);(Pin 128827 483 54);(Pin 129004 483 55)] (Pin 0 0 0).
Definition saved q:=nth (Z.to_nat q) [(Pin 117905 313 58);(Pin 118084 313 63);(Pin 118263 313 67);(Pin 118441 313 71);(Pin 118616 313 75);(Pin 118798 313 79);(Pin 118978 313 83);(Pin 119154 313 87);(Pin 119336 313 91);(Pin 119513 313 95);(Pin 119692 313 99);(Pin 119872 313 103);(Pin 120050 313 107);(Pin 120229 313 111);(Pin 120408 313 115);(Pin 120586 313 119);(Pin 120764 313 123);(Pin 120941 313 127);(Pin 121122 313 131);(Pin 121300 313 135);(Pin 121478 313 139);(Pin 121659 313 143);(Pin 121835 313 147);(Pin 122014 313 151);(Pin 122194 313 155);(Pin 122371 313 159);(Pin 122551 313 163);(Pin 122726 313 167);(Pin 122907 313 171);(Pin 123086 313 175);(Pin 123263 313 179);(Pin 123443 313 183);(Pin 123621 313 187);(Pin 123799 313 191);(Pin 123980 313 195);(Pin 124156 313 199);(Pin 124336 313 203);(Pin 124514 313 207);(Pin 124693 313 211);(Pin 124870 313 215);(Pin 125047 313 219);(Pin 125226 313 223);(Pin 125412 313 227);(Pin 125593 313 231);(Pin 125768 313 235);(Pin 125949 313 239);(Pin 126126 313 243);(Pin 126302 313 247);(Pin 126480 313 251);(Pin 126656 313 255);(Pin 126836 313 259);(Pin 127010 313 263);(Pin 127186 313 267);(Pin 127367 313 271);(Pin 127543 313 275);(Pin 127720 313 279);(Pin 127881 313 283);(Pin 128037 313 287);(Pin 128193 313 291);(Pin 128350 313 295);(Pin 128506 313 299);(Pin 128668 313 303);(Pin 128835 313 307);(Pin 129012 313 311)] (Pin 0 0 0).

Definition verified f q :=
 latch f q 13 4 /\ latch f q 11 6 /\
 route_eq f (b4 (route q)) 1 (VExprCond (ref (top (line q))) (RV.lit 1 1) (ref (old q 13))) /\
 route_eq f (b6 (route q)) 1 (VExprCond (ref (response (port_at q))) (RV.lit 1 1) (ref (saved q))) /\
 route_eq f (saved q) 1 (VExprCond (ref (sta (port_at q))) (RV.lit 1 0) (ref (old q 11))) /\
 route_eq f (test2 (line q)) 1 (VExprBinOp VBinLAnd (ref (b5 (route q))) (ref (test1 (line q)))) /\
 route_eq f (guard (line q)) 1 (VExprBinOp VBinLAnd (ref (both q)) (ref (none q))) /\
 route_eq f (both q) 1 (VExprBinOp VBinLAnd (ref (std (port_at q))) (ref (old q 11))) /\
 route_eq f (none q) 1 (VExprUniOp VUniNot (ref (prev (line q)))).
Local Definition memob := (WbRobMask.cache [313;314;482;483;484;501;809;856;857]%nat).

Import StqFastTypeQBPayloadPins (latch_b, row_b, latch_sound, row_sound).
Local Definition checked_b f q :=
 latch_b f q 13 4 && latch_b f q 11 6 &&
 row_b f (b4 (route q)) 1 (VExprCond (ref (top (line q))) (RV.lit 1 1) (ref (old q 13))) &&
 row_b f (b6 (route q)) 1 (VExprCond (ref (response (port_at q))) (RV.lit 1 1) (ref (saved q))) &&
 row_b f (saved q) 1 (VExprCond (ref (sta (port_at q))) (RV.lit 1 0) (ref (old q 11))) &&
 row_b f (test2 (line q)) 1 (VExprBinOp VBinLAnd (ref (b5 (route q))) (ref (test1 (line q)))) &&
 row_b f (guard (line q)) 1 (VExprBinOp VBinLAnd (ref (both q)) (ref (none q))) &&
 row_b f (both q) 1 (VExprBinOp VBinLAnd (ref (std (port_at q))) (ref (old q 11))) &&
 row_b f (none q) 1 (VExprUniOp VUniNot (ref (prev (line q)))).

Local Lemma checked_sound f q : checked_b f q=true -> verified f q.
Proof.
 unfold checked_b,verified. rewrite !andb_true_iff. intro H.
 repeat match goal with H : _ /\ _ |- _ => destruct H end.
 repeat first [apply latch_sound;assumption|apply row_sound;assumption|apply conj].
Qed.
Local Lemma checked_list f ns :
 forallb (fun n=>checked_b f (Z.of_nat n)) ns = true ->
 fold_right (fun n P => verified f (Z.of_nat n) /\ P) True ns.
Proof.
 induction ns as [|n ns IH];cbn [forallb fold_right];auto.
 rewrite andb_true_iff. intros [A B]. exact (conj (checked_sound _ _ A) (IH B)).
Qed.
Definition tested ns := let f:=memob in fold_right (fun n P => verified f (Z.of_nat n) /\ P) True ns.
Lemma all_checked : tested (seq 0 64).
Proof. unfold tested. apply checked_list.
  vm_compute;reflexivity. Qed.
Lemma compatible (f g:nat -> nat -> option RV.equation) q :
  (forall p n, f p n = g p n) -> verified f q -> verified g q.
Proof.
  intros E C. unfold verified,latch,member,route_eq in C |- *.
  repeat rewrite E in C. exact C.
Qed.
Lemma valid q : 0 <= q < 64 -> verified (row_at cells) q.
Proof.
  intro Q.
  assert (C : verified memob q).
  { assert (N : In (Z.to_nat q) (seq 0 64)) by (apply in_seq;lia).
    pose proof all_checked as K. revert N K. generalize (seq 0 64).
    induction l as [|n ns IH];[contradiction|]. intros [E|N] [P R].
    - rewrite E,Z2Nat.id in P by lia. exact P.
    - now apply IH. }
  exact (compatible _ _ _ (WbRobMask.cache_ok _) C).
Qed.

End StqFastTypeQBPayloadMore.
