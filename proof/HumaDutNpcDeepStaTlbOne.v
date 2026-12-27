From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck HumaDutMatchFtqLogic
 HumaDutPtwNextOneHot HumaDutReclaim HumaDutPack.

Module NpcDeepStaTlbOne.
Import ArbBus NpcBankCheck.
Definition bits0:= (Cat (Cat (Cat (Cat (Cat (Cat (Wire 1 (Tap 92515 1 None 521 904)) (Wire 1 (Tap 92510 1 None 521 903))) (Cat (Wire 1 (Tap 92506 1 None 521 902)) (Wire 1 (Tap 92501 1 None 521 901)))) (Cat (Cat (Wire 1 (Tap 92497 1 None 521 900)) (Wire 1 (Tap 92492 1 None 521 899))) (Cat (Wire 1 (Tap 92487 1 None 521 898)) (Wire 1 (Tap 92482 1 None 521 897))))) (Cat (Cat (Cat (Wire 1 (Tap 92478 1 None 521 896)) (Wire 1 (Tap 92473 1 None 521 895))) (Cat (Wire 1 (Tap 92469 1 None 521 894)) (Wire 1 (Tap 92464 1 None 521 893)))) (Cat (Cat (Wire 1 (Tap 92460 1 None 521 892)) (Wire 1 (Tap 92455 1 None 521 891))) (Cat (Wire 1 (Tap 92451 1 None 521 890)) (Wire 1 (Tap 92446 1 None 521 889)))))) (Cat (Cat (Cat (Cat (Wire 1 (Tap 92441 1 None 521 888)) (Wire 1 (Tap 92436 1 None 521 887))) (Cat (Wire 1 (Tap 92432 1 None 521 886)) (Wire 1 (Tap 92427 1 None 521 885)))) (Cat (Cat (Wire 1 (Tap 92423 1 None 521 884)) (Wire 1 (Tap 92418 1 None 521 883))) (Cat (Wire 1 (Tap 92414 1 None 521 882)) (Wire 1 (Tap 92409 1 None 521 881))))) (Cat (Cat (Cat (Wire 1 (Tap 92405 1 None 521 880)) (Wire 1 (Tap 92400 1 None 521 879))) (Cat (Wire 1 (Tap 92396 1 None 521 878)) (Wire 1 (Tap 92391 1 None 521 877)))) (Cat (Cat (Wire 1 (Tap 92387 1 None 521 876)) (Wire 1 (Tap 92382 1 None 521 875))) (Cat (Wire 1 (Tap 92378 1 None 521 874)) (Wire 1 (Tap 92373 1 None 521 873))))))) (Cat (Cat (Cat (Cat (Cat (Wire 1 (Tap 92369 1 None 521 872)) (Wire 1 (Tap 92364 1 None 521 871))) (Cat (Wire 1 (Tap 92360 1 None 521 870)) (Wire 1 (Tap 92355 1 None 521 869)))) (Cat (Cat (Wire 1 (Tap 92351 1 None 521 868)) (Wire 1 (Tap 92346 1 None 521 867))) (Cat (Wire 1 (Tap 92342 1 None 521 866)) (Wire 1 (Tap 92337 1 None 521 865))))) (Cat (Cat (Cat (Wire 1 (Tap 92333 1 None 521 864)) (Wire 1 (Tap 92328 1 None 521 863))) (Cat (Wire 1 (Tap 92324 1 None 521 862)) (Wire 1 (Tap 92319 1 None 521 861)))) (Cat (Cat (Wire 1 (Tap 92315 1 None 521 860)) (Wire 1 (Tap 92310 1 None 521 859))) (Cat (Wire 1 (Tap 92305 1 None 521 858)) (Wire 1 (Tap 92300 1 None 521 857)))))) (Cat (Cat (Cat (Cat (Wire 1 (Tap 92296 1 None 521 856)) (Wire 1 (Tap 92291 1 None 521 855))) (Cat (Wire 1 (Tap 92287 1 None 521 854)) (Wire 1 (Tap 92282 1 None 521 853)))) (Cat (Cat (Wire 1 (Tap 92278 1 None 521 852)) (Wire 1 (Tap 92273 1 None 521 851))) (Cat (Wire 1 (Tap 92269 1 None 521 850)) (Wire 1 (Tap 92264 1 None 521 849))))) (Cat (Cat (Cat (Wire 1 (Tap 92259 1 None 521 848)) (Wire 1 (Tap 92254 1 None 521 847))) (Cat (Wire 1 (Tap 92250 1 None 521 846)) (Wire 1 (Tap 92245 1 None 521 845)))) (Cat (Cat (Wire 1 (Tap 92241 1 None 521 844)) (Wire 1 (Tap 92237 1 None 521 843))) (Cat (Wire 1 (Tap 92232 1 None 521 842)) (Wire 1 (Tap 92228 1 None 521 841)))))))) .
Definition bits1:= (Cat (Cat (Cat (Cat (Cat (Cat (Wire 1 (Tap 93059 1 None 521 1096)) (Wire 1 (Tap 93054 1 None 521 1095))) (Cat (Wire 1 (Tap 93050 1 None 521 1094)) (Wire 1 (Tap 93046 1 None 521 1093)))) (Cat (Cat (Wire 1 (Tap 93041 1 None 521 1092)) (Wire 1 (Tap 93037 1 None 521 1091))) (Cat (Wire 1 (Tap 93033 1 None 521 1090)) (Wire 1 (Tap 93028 1 None 521 1089))))) (Cat (Cat (Cat (Wire 1 (Tap 93024 1 None 521 1088)) (Wire 1 (Tap 93019 1 None 521 1087))) (Cat (Wire 1 (Tap 93014 1 None 521 1086)) (Wire 1 (Tap 93010 1 None 521 1085)))) (Cat (Cat (Wire 1 (Tap 93006 1 None 521 1084)) (Wire 1 (Tap 93001 1 None 521 1083))) (Cat (Wire 1 (Tap 92997 1 None 521 1082)) (Wire 1 (Tap 92993 1 None 521 1081)))))) (Cat (Cat (Cat (Cat (Wire 1 (Tap 92988 1 None 521 1080)) (Wire 1 (Tap 92984 1 None 521 1079))) (Cat (Wire 1 (Tap 92980 1 None 521 1078)) (Wire 1 (Tap 92974 1 None 521 1077)))) (Cat (Cat (Wire 1 (Tap 92970 1 None 521 1076)) (Wire 1 (Tap 92966 1 None 521 1075))) (Cat (Wire 1 (Tap 92961 1 None 521 1074)) (Wire 1 (Tap 92957 1 None 521 1073))))) (Cat (Cat (Cat (Wire 1 (Tap 92953 1 None 521 1072)) (Wire 1 (Tap 92948 1 None 521 1071))) (Cat (Wire 1 (Tap 92944 1 None 521 1070)) (Wire 1 (Tap 92940 1 None 521 1069)))) (Cat (Cat (Wire 1 (Tap 92935 1 None 521 1068)) (Wire 1 (Tap 92931 1 None 521 1067))) (Cat (Wire 1 (Tap 92927 1 None 521 1066)) (Wire 1 (Tap 92922 1 None 521 1065))))))) (Cat (Cat (Cat (Cat (Cat (Wire 1 (Tap 92918 1 None 521 1064)) (Wire 1 (Tap 92914 1 None 521 1063))) (Cat (Wire 1 (Tap 92909 1 None 521 1062)) (Wire 1 (Tap 92905 1 None 521 1061)))) (Cat (Cat (Wire 1 (Tap 92900 1 None 521 1060)) (Wire 1 (Tap 92896 1 None 521 1059))) (Cat (Wire 1 (Tap 92891 1 None 521 1058)) (Wire 1 (Tap 92887 1 None 521 1057))))) (Cat (Cat (Cat (Wire 1 (Tap 92882 1 None 521 1056)) (Wire 1 (Tap 92878 1 None 521 1055))) (Cat (Wire 1 (Tap 92873 1 None 521 1054)) (Wire 1 (Tap 92869 1 None 521 1053)))) (Cat (Cat (Wire 1 (Tap 92864 1 None 521 1052)) (Wire 1 (Tap 92860 1 None 521 1051))) (Cat (Wire 1 (Tap 92855 1 None 521 1050)) (Wire 1 (Tap 92851 1 None 521 1049)))))) (Cat (Cat (Cat (Cat (Wire 1 (Tap 92846 1 None 521 1048)) (Wire 1 (Tap 92841 1 None 521 1047))) (Cat (Wire 1 (Tap 92836 1 None 521 1046)) (Wire 1 (Tap 92832 1 None 521 1045)))) (Cat (Cat (Wire 1 (Tap 92827 1 None 521 1044)) (Wire 1 (Tap 92823 1 None 521 1043))) (Cat (Wire 1 (Tap 92818 1 None 521 1042)) (Wire 1 (Tap 92814 1 None 521 1041))))) (Cat (Cat (Cat (Wire 1 (Tap 92809 1 None 521 1040)) (Wire 1 (Tap 92805 1 None 521 1039))) (Cat (Wire 1 (Tap 92800 1 None 521 1038)) (Wire 1 (Tap 92795 1 None 521 1037)))) (Cat (Cat (Wire 1 (Tap 92790 1 None 521 1036)) (Wire 1 (Tap 92786 1 None 521 1035))) (Cat (Wire 1 (Tap 92781 1 None 521 1034)) (Wire 1 (Tap 92777 1 None 521 1033)))))))) .
Definition bits2:= (Cat (Cat (Cat (Cat (Cat (Cat (Wire 1 (Tap 93779 1 None 522 167)) (Wire 1 (Tap 93771 1 None 522 166))) (Cat (Wire 1 (Tap 93763 1 None 522 165)) (Wire 1 (Tap 93756 1 None 522 164)))) (Cat (Cat (Wire 1 (Tap 93748 1 None 522 163)) (Wire 1 (Tap 93741 1 None 522 162))) (Cat (Wire 1 (Tap 93734 1 None 522 161)) (Wire 1 (Tap 93726 1 None 522 160))))) (Cat (Cat (Cat (Wire 1 (Tap 93719 1 None 522 159)) (Wire 1 (Tap 93712 1 None 522 158))) (Cat (Wire 1 (Tap 93704 1 None 522 157)) (Wire 1 (Tap 93697 1 None 522 156)))) (Cat (Cat (Wire 1 (Tap 93689 1 None 522 155)) (Wire 1 (Tap 93681 1 None 522 154))) (Cat (Wire 1 (Tap 93674 1 None 522 153)) (Wire 1 (Tap 93667 1 None 522 152)))))) (Cat (Cat (Cat (Cat (Wire 1 (Tap 93659 1 None 522 151)) (Wire 1 (Tap 93652 1 None 522 150))) (Cat (Wire 1 (Tap 93645 1 None 522 149)) (Wire 1 (Tap 93637 1 None 522 148)))) (Cat (Cat (Wire 1 (Tap 93630 1 None 522 147)) (Wire 1 (Tap 93623 1 None 522 146))) (Cat (Wire 1 (Tap 93615 1 None 522 145)) (Wire 1 (Tap 93608 1 None 522 144))))) (Cat (Cat (Cat (Wire 1 (Tap 93601 1 None 522 143)) (Wire 1 (Tap 93593 1 None 522 142))) (Cat (Wire 1 (Tap 93586 1 None 522 141)) (Wire 1 (Tap 93579 1 None 522 140)))) (Cat (Cat (Wire 1 (Tap 93571 1 None 522 139)) (Wire 1 (Tap 93564 1 None 522 138))) (Cat (Wire 1 (Tap 93557 1 None 522 137)) (Wire 1 (Tap 93549 1 None 522 136))))))) (Cat (Cat (Cat (Cat (Cat (Wire 1 (Tap 93542 1 None 522 135)) (Wire 1 (Tap 93535 1 None 522 134))) (Cat (Wire 1 (Tap 93527 1 None 522 133)) (Wire 1 (Tap 93520 1 None 522 132)))) (Cat (Cat (Wire 1 (Tap 93513 1 None 522 131)) (Wire 1 (Tap 93505 1 None 522 130))) (Cat (Wire 1 (Tap 93498 1 None 522 129)) (Wire 1 (Tap 93491 1 None 522 128))))) (Cat (Cat (Cat (Wire 1 (Tap 93483 1 None 522 127)) (Wire 1 (Tap 93476 1 None 522 126))) (Cat (Wire 1 (Tap 93468 1 None 522 125)) (Wire 1 (Tap 93460 1 None 522 124)))) (Cat (Cat (Wire 1 (Tap 93453 1 None 522 123)) (Wire 1 (Tap 93446 1 None 522 122))) (Cat (Wire 1 (Tap 93438 1 None 522 121)) (Wire 1 (Tap 93431 1 None 522 120)))))) (Cat (Cat (Cat (Cat (Wire 1 (Tap 93424 1 None 522 119)) (Wire 1 (Tap 93416 1 None 522 118))) (Cat (Wire 1 (Tap 93409 1 None 522 117)) (Wire 1 (Tap 93402 1 None 522 116)))) (Cat (Cat (Wire 1 (Tap 93393 1 None 522 115)) (Wire 1 (Tap 93386 1 None 522 114))) (Cat (Wire 1 (Tap 93379 1 None 522 113)) (Wire 1 (Tap 93371 1 None 522 112))))) (Cat (Cat (Cat (Wire 1 (Tap 93364 1 None 522 111)) (Wire 1 (Tap 93357 1 None 522 110))) (Cat (Wire 1 (Tap 93349 1 None 522 109)) (Wire 1 (Tap 93342 1 None 522 108)))) (Cat (Cat (Wire 1 (Tap 93335 1 None 522 107)) (Wire 1 (Tap 93327 1 None 522 106))) (Cat (Wire 1 (Tap 93319 1 None 522 105)) (Wire 1 (Tap 93312 1 None 522 104)))))))) .
Definition pages:=[521;522;523;524;526]%nat.

Definition mask:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n) pages) (seq 0 527).
Definition bits i:=if Nat.eqb i 0 then bits0 else if Nat.eqb i 1 then bits1 else bits2.
Definition neg i:=nth i [L 92516 523 502;L 93060 523 504;L 93780 523 506] (L 0 0 0).
Definition inc i:=nth i [L 92517 524 546;L 93061 524 547;L 93781 524 548] (L 0 0 0).
Definition out i:=nth i [L 92518 526 276;L 93062 526 277;L 93782 526 278] (L 0 0 0).
Definition check f i:=
 busb f (bits i) && (width (bits i)=?64) &&
 drive f (neg i) 64 (VExprUniOp VUniNeg (RV.resize 64 (expr (bits i)))) &&
 drive f (inc i) 64 (VExprBinOp VBinAdd (op (neg i)) (RV.lit 64 1)) &&
 drive f (out i) 64 (VExprBinOp VBinBAnd (expr (bits i)) (op (inc i))).
Lemma checked:forallb (check (ResultCheck.cache mask)) (seq 0 3)=true.
Proof. vm_compute;reflexivity. Qed.

From Huma Require Import HumaNative.
Import Select MatchFtqBus.
Lemma data d st l:observed d st -> (l<3)%nat ->
 let x:=val st (bits l) in word st (id (out l))=Z.land x ((-x) mod 2^64).
Proof.
 intros H I x. pose proof (proj1 (forallb_forall _ _) checked l (proj2 (in_seq 3 0 l) ltac:(lia))) as V0.
 unfold check in V0. rewrite !andb_true_iff,Z.eqb_eq in V0. destruct V0 as [[[[F T] A] B] C].
 apply drive_ok in A,B,C. pose proof (ArbBus.evaluate _ _ _ H (bus_ok _ _ F)) as D.
 rewrite T in D. fold x in D. destruct D as [W V].
 assert (N:rd d st (id (neg l))=value 64 (2^64-1-x)).
 { apply (compute _ _ H _ _ _ _ _ _ A). apply Pack.resize_same;[lia|lia|].
    exact (proj2 (MatchFtqBus.invert d st 64 (RV.resize 64 (expr (bits l))) x
     (conj W (Pack.resize_same d st 64 (expr (bits l)) x ltac:(lia) W V)))). }
 assert (Y:good d st 64 (node (id (inc l))) ((-x) mod 2^64)).
 { assert (R:0<=(-x) mod 2^64<2^64) by (apply Z.mod_pos_bound;lia).
   split;[exact R|]. apply (compute _ _ H _ _ _ _ _ _ B).
   unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in N. rewrite N.
   change (value 64 (Z.land ((((2^64-1-x) mod 2^64+1) mod 2^64) mod 2^64) (Z.ones 64))=value 64 ((-x) mod 2^64)).
   rewrite Z.land_ones,!Z.mod_mod by lia. rewrite (Z.mod_small (2^64-1-x) (2^64)) by lia.
   replace (2^64-1-x+1) with (-x+1*2^64) by lia. rewrite Z.mod_add by lia. reflexivity. }
 exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ C ltac:(lia)
    (clear_bits _ _ 64 ltac:(lia) (expr (bits l)) _ _ _ (conj W V) Y))).
Qed.

Definition chosen st i q:=pick st 1 (ReadZero.t (out i) 64 q)=?1.
Lemma least d st i p q:observed d st -> (i<3)%nat -> 0<=p<q -> q<64 ->
 chosen st i q=true -> chosen st i p=false.
Proof.
 intros H I P Q. change ((bitSlice (word st (id(out i))) q (q+1)=?1)=true ->
 (bitSlice (word st (id(out i))) p (p+1)=?1)=false).
 rewrite !Reclaim.extract,(data _ _ _ H I),!Z.land_spec,Z.mod_pow2_bits_low by lia.
 rewrite andb_true_iff. intros [A B]. rewrite (PtwOneHot.least _ _ _ P A B). reflexivity.
Qed.
End NpcDeepStaTlbOne.
