From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero Select.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutLoadAddress HumaDutArbBus.

From Huma Require Import HumaDutExLoadMaskCore.
From Huma Require Import HumaDutNpcBankCheck.
Module NpcDeepLdRotate.

Definition whole (l:link) := Tap (id l) 1 None (ReadZero.page l) (idx l).
Definition bank := (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 155598 296 535)))
 (ArbBus.Wire 1 (whole (ReadZero.L 155142 296 533))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 154739 296 531)))
 (ArbBus.Wire 1 (whole (ReadZero.L 154334 296 529)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 153928 296 527)))
 (ArbBus.Wire 1 (whole (ReadZero.L 153533 296 525))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 153131 296 523)))
 (ArbBus.Wire 1 (whole (ReadZero.L 152733 296 521))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 152330 296 519)))
 (ArbBus.Wire 1 (whole (ReadZero.L 151894 296 517))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 151459 296 515)))
 (ArbBus.Wire 1 (whole (ReadZero.L 151073 296 513)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 150674 296 511)))
 (ArbBus.Wire 1 (whole (ReadZero.L 150294 296 509))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 149889 296 507)))
 (ArbBus.Wire 1 (whole (ReadZero.L 149454 296 505)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 149018 296 503)))
 (ArbBus.Wire 1 (whole (ReadZero.L 148634 296 501))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 148232 296 499)))
 (ArbBus.Wire 1 (whole (ReadZero.L 147847 296 497)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 147452 296 495)))
 (ArbBus.Wire 1 (whole (ReadZero.L 147018 296 493))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 146582 296 491)))
 (ArbBus.Wire 1 (whole (ReadZero.L 146185 296 489))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 145787 296 487)))
 (ArbBus.Wire 1 (whole (ReadZero.L 145396 296 485))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 145002 296 483)))
 (ArbBus.Wire 1 (whole (ReadZero.L 144582 296 481)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 144145 296 479)))
 (ArbBus.Wire 1 (whole (ReadZero.L 143736 296 477))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 143346 296 475)))
 (ArbBus.Wire 1 (whole (ReadZero.L 142945 296 473))))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 142554 296 471)))
 (ArbBus.Wire 1 (whole (ReadZero.L 142148 296 469))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 141710 296 467)))
 (ArbBus.Wire 1 (whole (ReadZero.L 141283 296 465)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 140899 296 463)))
 (ArbBus.Wire 1 (whole (ReadZero.L 140502 296 461))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 140112 296 459)))
 (ArbBus.Wire 1 (whole (ReadZero.L 139712 296 457))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 139277 296 455)))
 (ArbBus.Wire 1 (whole (ReadZero.L 138842 296 453))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 138457 296 451)))
 (ArbBus.Wire 1 (whole (ReadZero.L 138057 296 449)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 137676 296 447)))
 (ArbBus.Wire 1 (whole (ReadZero.L 137274 296 445))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 136839 296 443)))
 (ArbBus.Wire 1 (whole (ReadZero.L 136400 296 441)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 136017 296 439)))
 (ArbBus.Wire 1 (whole (ReadZero.L 135615 296 437))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 135234 296 435)))
 (ArbBus.Wire 1 (whole (ReadZero.L 134832 296 433)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 134400 296 431)))
 (ArbBus.Wire 1 (whole (ReadZero.L 133963 296 429))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 133570 296 427)))
 (ArbBus.Wire 1 (whole (ReadZero.L 133171 296 425))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 132780 296 423)))
 (ArbBus.Wire 1 (whole (ReadZero.L 132414 296 421))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 132015 296 419)))
 (ArbBus.Wire 1 (whole (ReadZero.L 131596 296 417)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 131205 296 415)))
 (ArbBus.Wire 1 (whole (ReadZero.L 130791 296 413))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 130377 296 411)))
 (ArbBus.Wire 1 (whole (ReadZero.L 129965 296 409))))))))).
Lemma width : ArbBus.width bank=64.
Proof. reflexivity. Qed.
Lemma valid : ArbBus.valid bank.
Proof.
 apply (NpcBankCheck.bus_ok (map (fun n=>Nat.eqb n 296) (seq 0 297))).
 vm_compute;reflexivity.
Qed.

Definition pair := join 128 64 (ArbBus.expr bank) (ArbBus.expr bank).
Definition head st := word st 247229.
Lemma twice z x : 0<=x<128 -> Z.testbit (parts z z 64 64) x = Z.testbit z (x mod 64).
Proof.
 intro X. unfold parts. rewrite Z.lor_spec. destruct (Z_lt_ge_dec x 64).
 - rewrite Z.shiftl_spec_low,Z.mod_pow2_bits_low,(Z.mod_small x 64) by lia;reflexivity.
 - rewrite Z.shiftl_spec,Z.mod_pow2_bits_low,Z.mod_pow2_bits_high,orb_false_r by lia.
   assert (x mod 64 = x-64) by (symmetry;apply Z.mod_unique with 1;lia).
   congruence.
Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.

Lemma rotate i : 0<=i<64 ->
 Z.testbit (word st 157138) i=Z.testbit (ArbBus.val st bank) ((i+head st) mod 64).
Proof.
 intro I. pose proof (ArbBus.evaluate d st _ H valid) as V. rewrite width in V.
 pose proof (LoadAddress.combine d st 64 64 _ _ _ _ ltac:(lia) ltac:(lia) V V) as E.
 set (v:=ArbBus.val st bank) in *. set (p:=parts v v 64 64) in *.
 change (good d st 128 pair p) in E.
 destruct (PhysicalPc.get d st H 247229 6 856 719 ltac:(vm_compute;auto)) as [B T].
 fold (head st) in B,T. destruct E as [P W].
 assert (A:rd d st 157138=value 128 (Z.shiftr p (head st) mod 2^128)).
 { apply (compute d st H 157138 128 298 840 (VExprBinOp VBinShr pair (node 247229))
     _ ltac:(vm_compute;reflexivity)).
   apply ExLoadMask.truncate;[lia|]. unfold ev. cbn [evalExpr]. unfold ev in W. rewrite W.
   unfold node. cbn [evalExpr]. unfold rd in T. rewrite T.
   change (value 128 (Z.shiftr (p mod 2^128) (head st mod 2^6))=value 128 (Z.shiftr p (head st))).
   now rewrite (Z.mod_small _ _ P),(Z.mod_small _ _ B). }
 rewrite (proj1 (typed d st H 298 840 157138 128 ltac:(vm_compute;auto))) in A.
 unfold word at 1. rewrite A.
 change (Z.testbit (Z.shiftr p (head st) mod 2^128) i=Z.testbit v ((i+head st) mod 64)).
 rewrite Z.mod_pow2_bits_low,Z.shiftr_spec by lia. apply twice. lia.
Qed.
End Logic.
End NpcDeepLdRotate.
