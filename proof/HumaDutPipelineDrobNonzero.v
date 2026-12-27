From Huma Require Import HumaDutStore.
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
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutTrace HumaDutEdge.

Import HumaNative.

From Huma Require Import HumaDutStqStaMode HumaDutWalkNext.

From Huma Require Import HumaDutNpcDeepStaTlbRecord HumaDutNpcDeepStaTlbChannel
 HumaDutPtwNextDrobCheck HumaDutPtwNextDrobStep HumaDutPtwNextDrobHistory HumaDutPtwNextDrobRead
 HumaDutPtwNextDrob HumaDutPtwNextDport HumaDutPipelineSv32Store HumaDutStqStaMode HumaDutCapture
 HumaDutMatchFtqLogic.

From Huma Require Import HumaDutNpcDeepStaTlbLast HumaDutNpcDeepStaTlbRoute HumaDutNpcDeepStaTlbPins
 HumaDutMatchDecodeBus HumaDutCsrIrq HumaDutGuard HumaDutReadRoute.
Module PipelineDrobNonzero.
Import PtwDrobCheck PtwDrobStep PtwDrobHistory NpcDeepStaTlbPins NpcDeepStaTlbRoute.
Definition masks:=[L 59074 481 930;
 L 62940 482 6;
 L 66819 482 22;
 L 70752 482 38;
 L 74651 482 54;
 L 78436 482 70;
 L 82282 482 86;
 L 86193 482 102;
 L 59320 481 931;
 L 63179 482 7;
 L 67066 482 23;
 L 70998 482 39;
 L 74888 482 55;
 L 78667 482 71;
 L 82523 482 87;
 L 86437 482 103;
 L 59566 481 932;
 L 63418 482 8;
 L 67312 482 24;
 L 71244 482 40;
 L 75129 482 56;
 L 78902 482 72;
 L 82767 482 88;
 L 86679 482 104;
 L 59806 481 933;
 L 63658 482 9;
 L 67558 482 25;
 L 71490 482 41;
 L 75369 482 57;
 L 79136 482 73;
 L 83012 482 89;
 L 86923 482 105;
 L 60045 481 934;
 L 63897 482 10;
 L 67804 482 26;
 L 71736 482 42;
 L 75608 482 58;
 L 79371 482 74;
 L 83256 482 90;
 L 87167 482 106;
 L 60284 481 935;
 L 64140 482 11;
 L 68050 482 27;
 L 71982 482 43;
 L 75852 482 59;
 L 79614 482 75;
 L 83501 482 91;
 L 87411 482 107;
 L 60524 481 936;
 L 64386 482 12;
 L 68296 482 28;
 L 72228 482 44;
 L 76098 482 60;
 L 79858 482 76;
 L 83746 482 92;
 L 87656 482 108;
 L 60762 481 937;
 L 64627 482 13;
 L 68542 482 29;
 L 72474 482 45;
 L 76331 482 61;
 L 80099 482 77;
 L 83999 482 93;
 L 87899 482 109;
 L 61009 481 938;
 L 64865 482 14;
 L 68786 482 30;
 L 72714 482 46;
 L 76571 482 62;
 L 80341 482 78;
 L 84242 482 94;
 L 88143 482 110;
 L 61253 481 939;
 L 65104 482 15;
 L 69033 482 31;
 L 72952 482 47;
 L 76802 482 63;
 L 80583 482 79;
 L 84487 482 95;
 L 88387 482 111;
 L 61493 482 0;
 L 65344 482 16;
 L 69279 482 32;
 L 73197 482 48;
 L 77037 482 64;
 L 80824 482 80;
 L 84729 482 96;
 L 88630 482 112;
 L 61732 482 1;
 L 65583 482 17;
 L 69523 482 33;
 L 73438 482 49;
 L 77271 482 65;
 L 81065 482 81;
 L 84974 482 97;
 L 88873 482 113;
 L 61971 482 2;
 L 65841 482 18;
 L 69770 482 34;
 L 73675 482 50;
 L 77505 482 66;
 L 81309 482 82;
 L 85217 482 98;
 L 89117 482 114;
 L 62211 482 3;
 L 66091 482 19;
 L 70016 482 35;
 L 73919 482 51;
 L 77739 482 67;
 L 81553 482 83;
 L 85461 482 99;
 L 89361 482 115;
 L 62453 482 4;
 L 66337 482 20;
 L 70262 482 36;
 L 74161 482 52;
 L 77972 482 68;
 L 81797 482 84;
 L 85705 482 100;
 L 89605 482 116;
 L 62697 482 5;
 L 66575 482 21;
 L 70508 482 37;
 L 74407 482 53;
 L 78204 482 69;
 L 82041 482 85;
 L 85949 482 101;
 L 89867 482 117].
Definition other q:=nth (Z.to_nat q) masks (L 0 0 0).
Definition pages0:=[481;482;483]%nat.
Definition check0 f q:=widthb f (other q) 1 &&
 check_gate f (erase (slot q)) (VExprBinOp VBinLOr (node 103886) (op (other q))).
Definition all0 f:=forallb (fun i=>check0 f (Z.of_nat i)) (seq 0 128).
Lemma clear q:0<=q<128 -> atwidth (other q) 1 /\
 drives (erase (slot q)) 1 (VExprBinOp VBinLOr (node 103886) (op (other q))).
Proof.
 intro Q. assert (C:all0 (cache cells pages0)=true)
 by (vm_compute;reflexivity).
 unfold all0 in C. apply forallb_forall with (x:=Z.to_nat q) in C;[|apply in_seq;lia].
 rewrite Z2Nat.id in C by lia. destruct (andb_prop _ _ C) as [A B].
 split;[apply size_ok;unfold widthb,cell in *;rewrite cache_ok in A;exact A|exact (gate_ok _ _ _ B)].
Qed.
Lemma boot init env s q:DutTrace.legal init env s O -> 0<=q<128 -> ~live (fst(s O)) q.
Proof.
 intros L Q. destruct (MatchDecodeBus.reset _ _ _ _ L) as [d [H B]].
 assert (Z0:MatchDecodeBus.powered (env O)=false).
 { destruct L as (b & i & o & t & _ & _ & _ & _ & _ & [_ Z0] & _).
   change (sfind 2 (env O)=NativeStore.value 1 0) in Z0. unfold MatchDecodeBus.powered,flag,word. rewrite Z0. reflexivity. }
 rewrite Z0 in B.
 assert (N:PhysicalGuard.read d (fst(s O)) 103886 true).
 { apply (compute _ _ H 103886 1 12 1237 (VExprUniOp VUniNot (node 2)) _ ltac:(vm_compute;reflexivity)).
   unfold node,ev,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in B. rewrite B. reflexivity. }
 destruct (clear q Q) as [A R].
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ R N (tap_bit _ _ H _ _ _ A)) as T.
 unfold live. rewrite (ReadRoute.bit_value _ _ _ _ T). discriminate.
Qed.
Lemma routed st q xs p:route st q xs=Some p -> In p (map destination xs).
Proof.
 induction xs as [|a xs IH];[discriminate|].
 cbn [route]. destruct (fire st q a);[intros E;inversion E;now left|intro E;right;exact (IH E)].
Qed.
Lemma channel init env s j q p:DutTrace.legal init env s j -> 0<=q<128 -> selected (fst(s j)) q=Some p ->
 exists c,In c PtwDport.channels /\ p=id (PtwDport.result c).
Proof.
 intros L Q U. rewrite (selected_at _ _ _ _ _ L Q) in U.
 pose proof (routed _ _ _ _ U) as R.
 change (In p (rev (map (fun c=>id (PtwDport.result c)) PtwDport.channels))) in R.
 apply (proj2 (in_rev _ _)) in R. apply in_map_iff in R. destruct R as [c [E B]]. exists c;auto.
Qed.
Lemma found init env s j q:DutTrace.legal init env s j -> (0<j)%nat -> 0<=q<128 ->
 word (fst(s j)) (PtwDrobRead.bank q)<>0 ->
 exists k c,(0<k<j)%nat /\ In c PtwDport.channels /\ last_write s j q k (id (PtwDport.result c)).
Proof.
 induction j as [|j IH];[lia|]. intros L J Q Z0.
 pose proof (DutEdge.previous _ _ _ _ L) as M.
 pose proof (NpcDeepStaTlbLast.nonzero _ _ _ _ _ L Q Z0) as V.
 assert (Pos:(0<j)%nat) by (destruct j;[contradict V;exact (boot _ _ _ _ M Q)|lia]).
 destruct (selected (fst(s j)) q) as [p|] eqn:Sel.
 - destruct (channel _ _ _ _ _ _ M Q Sel) as [c [Y E]]. subst p.
   exists j,c. split;[lia|split;[exact Y|]]. split;[lia|split;[exact V|split;[exact Sel|intros;lia]]].
 - assert (NZ:word (fst(s j)) (PtwDrobRead.bank q)<>0).
   { rewrite <- (index q Q),(edge _ _ _ _ _ L (proved _ Q) V) in Z0.
     destruct (win _ _ _ Sel) as [Y|Y];[now rewrite Y in Z0|contradict Y;exact (index _ Q)]. }
   destruct (IH M Pos Q NZ) as (k&c&T&B&_&H&A&P).
   exists k,c. split;[lia|split;[exact B|]]. split;[lia|split;[exact H|split;[exact A|]]].
   intros t R. destruct (Nat.eq_dec t j) as [->|];[exact (conj V Sel)|apply P;lia].
Qed.
Theorem origin init env s j i:DutTrace.legal init env s j -> (0<j)%nat -> (i<8)%nat ->
 WalkNext.data (fst(s j)) i<>0 ->
 exists k c,(0<k<j)%nat /\ In c PtwDport.channels /\ PtwDrobHistory.origin s j i k (ReadZero.id (PtwDport.result c)).
Proof.
 intros L J I X.
 assert (A:PtwDrobRead.same (fst(s j)) i=true).
 { destruct (PtwDrobRead.same _ _) eqn:Y;[reflexivity|].
   destruct (Frame.at_edge _ _ _ _ L) as [d H].
   destruct (PtwDrobRead.routing _ I) as (G & D & _ & R).
   pose proof (tap_bit _ _ H _ _ _ G) as T. unfold PtwDrobRead.same in Y. rewrite Y in T.
   exfalso. apply X. exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false _ 0 R
     ltac:(lia) T (PhysicalPc.get _ _ H _ _ _ _ D) ltac:(split;[lia|reflexivity]))). }
 rewrite (PtwDrobRead.delivered _ _ _ _ _ L I A) in X.
 destruct (found _ _ _ _ _ L J (proj1 (PtwDrob.on_trace _ _ _ _ _ L I)) X) as (k&c&T&B&W).
 exists k,c. exact (conj T (conj B (conj A W))).
Qed.
End PipelineDrobNonzero.
