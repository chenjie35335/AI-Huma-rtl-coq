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
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutStqFastTypeScGrow HumaDutNpcDeepLdRotate.
From Huma Require Import HumaDutNpcDeepLdCuts.
Module NpcDeepLdReplay.
Import ReadZero NpcDeepLdCuts StqFastTypeScGrow.
Theorem ready d st i : observed d st -> 0<=i<64 ->
 Z.testbit (word st 331950) i=true -> Z.testbit (ArbBus.val st NpcDeepLdRotate.bank) i=true.
Proof.
 intros H I W.
 destruct (Z.testbit (ArbBus.val st NpcDeepLdRotate.bank) i) eqn:R;[reflexivity|].
 rewrite <- (undo d st H i I) in R.
 set (j:=(i+rot st) mod 64) in *.
 assert (J:0<=j<64) by (apply Z.mod_pos_bound;lia).
 pose proof (lowzero d st H j J (L 157138 298 840) ltac:(vm_compute;auto) R) as X157138.
 pose proof (mask d st H j J (L 157147 334 23) (low (L 157138 298 840) 128 64) (L 157146 329 462) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X157138) as X157147.
 pose proof (mask d st H j J (L 157219 343 23) (low (L 157138 298 840) 128 64) (L 157218 339 184) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X157138) as X157219.
 pose proof (mask d st H j J (L 157228 359 101) (op (L 157219 343 23)) (L 157227 358 143) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157219)) as X157228.
 pose proof (mask d st H j J (L 157300 360 469) (op (L 157219 343 23)) (L 157299 360 102) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157219)) as X157300.
 pose proof (mask d st H j J (L 157309 388 255) (op (L 157300 360 469)) (L 157308 386 212) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157300)) as X157309.
 pose proof (mask d st H j J (L 157381 392 808) (op (L 157300 360 469)) (L 157380 391 376) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157300)) as X157381.
 pose proof (mask d st H j J (L 157391 420 524) (op (L 157381 392 808)) (L 157389 418 662) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157381)) as X157391.
 pose proof (choice d st H _ (L 331995 521 648) (L 157476 520 231) (op (L 157147 334 23)) (RV.lit 64 0) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157147) (empty d st _)) as X331995.
 pose proof (choice d st H _ (L 331992 523 501) (L 157478 520 232) (op (L 157228 359 101)) (op (L 331995 521 648)) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157228) (NpcDeepLdCuts.left d st H _ _ X331995)) as X331992.
 pose proof (choice d st H _ (L 331988 524 545) (L 157481 520 233) (op (L 157309 388 255)) (op (L 331992 523 501)) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157309) (NpcDeepLdCuts.left d st H _ _ X331992)) as X331988.
 pose proof (choice d st H _ (L 331985 526 275) (L 157483 520 234) (op (L 157391 420 524)) (op (L 331988 524 545)) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157391) (NpcDeepLdCuts.left d st H _ _ X331988)) as X331985.
 pose proof (choice d st H _ (L 331981 528 139) (L 157491 526 271) (op (L 157147 334 23)) (RV.lit 64 0) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157147) (empty d st _)) as X331981.
 pose proof (choice d st H _ (L 331978 532 938) (L 157494 526 272) (op (L 157228 359 101)) (op (L 331981 528 139)) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157228) (NpcDeepLdCuts.left d st H _ _ X331981)) as X331978.
 pose proof (choice d st H _ (L 331974 535 479) (L 157496 526 273) (op (L 157309 388 255)) (op (L 331978 532 938)) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157309) (NpcDeepLdCuts.left d st H _ _ X331978)) as X331974.
 pose proof (choice d st H _ (L 331971 538 297) (L 157498 526 274) (op (L 157391 420 524)) (op (L 331974 535 479)) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157391) (NpcDeepLdCuts.left d st H _ _ X331974)) as X331971.
 pose proof (choice d st H _ (L 331968 539 864) (L 157513 538 292) (op (L 157147 334 23)) (RV.lit 64 0) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157147) (empty d st _)) as X331968.
 pose proof (choice d st H _ (L 331964 543 55) (L 157516 538 293) (op (L 157228 359 101)) (op (L 331968 539 864)) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157228) (NpcDeepLdCuts.left d st H _ _ X331968)) as X331964.
 pose proof (choice d st H _ (L 331961 563 29) (L 157520 538 294) (op (L 157309 388 255)) (op (L 331964 543 55)) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157309) (NpcDeepLdCuts.left d st H _ _ X331964)) as X331961.
 pose proof (choice d st H _ (L 331958 567 129) (L 157523 538 295) (op (L 157391 420 524)) (op (L 331961 563 29)) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157391) (NpcDeepLdCuts.left d st H _ _ X331961)) as X331958.
 pose proof (shifted d st H i I (L 157528 339 185) (L 157147 334 23) ltac:(vm_compute;reflexivity) X157147) as X157528.
 pose proof (shifted d st H i I (L 157530 528 140) (L 331985 526 275) ltac:(vm_compute;reflexivity) X331985) as X157530.
 pose proof (shifted d st H i I (L 157533 539 865) (L 331971 538 297) ltac:(vm_compute;reflexivity) X331971) as X157533.
 pose proof (shifted d st H i I (L 157537 569 369) (L 331958 567 129) ltac:(vm_compute;reflexivity) X331958) as X157537.
 pose proof (choice d st H _ (L 331956 520 230) (L 157469 518 145) (low (L 157528 339 185) 128 64) (RV.lit 64 0) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X157528 (empty d st _)) as X331956.
 pose proof (combine d st H i I (L 157531 532 939) (op (L 331956 520 230)) (low (L 157530 528 140) 128 64) ltac:(vm_compute;reflexivity) (NpcDeepLdCuts.left d st H _ _ X331956) X157530) as X157531.
 pose proof (choice d st H _ (L 331954 538 296) (L 331986 535 478) (op (L 157531 532 939)) (op (L 331956 520 230)) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157531) (NpcDeepLdCuts.left d st H _ _ X331956)) as X331954.
 pose proof (combine d st H i I (L 157534 543 56) (op (L 331954 538 296)) (low (L 157533 539 865) 128 64) ltac:(vm_compute;reflexivity) (NpcDeepLdCuts.left d st H _ _ X331954) X157533) as X157534.
 pose proof (choice d st H _ (L 331952 567 128) (L 331972 563 28) (op (L 157534 543 56)) (op (L 331954 538 296)) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157534) (NpcDeepLdCuts.left d st H _ _ X331954)) as X331952.
 pose proof (combine d st H i I (L 157538 571 1137) (op (L 331952 567 128)) (low (L 157537 569 369) 128 64) ltac:(vm_compute;reflexivity) (NpcDeepLdCuts.left d st H _ _ X331952) X157537) as X157538.
 pose proof (choice d st H _ (L 331950 575 331) (L 331959 573 460) (op (L 157538 571 1137)) (op (L 331952 567 128)) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (NpcDeepLdCuts.left d st H _ _ X157538) (NpcDeepLdCuts.left d st H _ _ X331952)) as X331950.

 pose proof (proj2 X331950) as E. change (Z.testbit (word st 331950) i=false) in E. congruence.
Qed.
End NpcDeepLdReplay.
