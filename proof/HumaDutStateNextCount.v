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
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
From Huma Require Import HumaDutResetEval HumaDutResetRows HumaDutInitialBoot HumaDutEdge HumaDutExDivTrace HumaDutLoadCore.
From Huma Require Import HumaDutPrf HumaDutDest HumaDutRobFlags HumaDutDestTrace HumaDutReclaim HumaDutRobDoneTally HumaDutRobDoneBase
 HumaDutMatchExtract HumaDutExLoadAgCheck HumaDutStq HumaDutSelect HumaDutPack.
Module StateNextCount.
Import Frame NativeStore Bus LoadLogic Select MatchExtract.
Definition old i:=Tap (Dest.row i) 147 (Some 88) 217 (42+i).
Definition matches rs p k w a b:=match get rs (fst p) (snd p) with
 | Some (RV.Eqn j u false None (VExprBinOp VBinBAnd (VExprCast m (VExprBinOp VBinAdd x y)) z))=>
 (k=?j)&&(w=?u)&&ExDivShape.same m (RV.num w)&&ExDivShape.same z (RV.lit w (2^w-1))&&
 ExDivShape.same x a && ExDivShape.same y b
 |_=>false end.
Lemma matches_ok rs p k w a b:matches rs p k w a b=true ->
 get rs (fst p) (snd p)=Some (assignment k w (VExprBinOp VBinAdd a b)).
Proof.
 unfold matches. destruct (get _ _ _) as [[j u [] [r|] e]|];try discriminate.
 destruct e as [| | | | | | | | | | | | | |op g z| |];try discriminate.
 destruct op;try discriminate. destruct g as [| | | | | | | | | | |m h| | | | |];try discriminate.
 destruct h as [| | | | | | | | | | | | | |o x y| |];try discriminate.
 destruct o;try discriminate. rewrite !andb_true_iff,!Z.eqb_eq.
 intros [[[[[-> ->] M] Z] X] Y]. apply ExDivShape.same_ok in M,Z,X,Y. now subst.
Qed.
Definition nets:=[
((Stq.Pin 183748 322 764),(Stq.Pin 183678 316 66),(Stq.Pin 183674 218 391));
((Stq.Pin 183750 325 212),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 183752 329 487),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 183753 334 232),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 183755 339 328),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 183756 343 164),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 183761 346 176),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 183767 348 267),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184003 322 766),(Stq.Pin 183915 316 68),(Stq.Pin 183905 218 792));
((Stq.Pin 184008 325 214),(Stq.Pin 183951 316 70),(Stq.Pin 183946 218 794));
((Stq.Pin 184011 329 489),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184016 334 234),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184019 339 330),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184024 343 166),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184027 346 178),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184032 348 268),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184290 322 768),(Stq.Pin 184132 316 71),(Stq.Pin 184131 219 176));
((Stq.Pin 184300 325 216),(Stq.Pin 184168 316 73),(Stq.Pin 184159 219 178));
((Stq.Pin 184310 329 491),(Stq.Pin 184208 316 75),(Stq.Pin 184201 219 180));
((Stq.Pin 184320 334 236),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184329 339 332),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184339 343 168),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184344 346 180),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184350 348 270),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184676 322 770),(Stq.Pin 184505 316 76),(Stq.Pin 184500 219 581));
((Stq.Pin 184678 325 218),(Stq.Pin 184548 316 78),(Stq.Pin 184542 219 583));
((Stq.Pin 184687 329 493),(Stq.Pin 184586 316 80),(Stq.Pin 184576 219 585));
((Stq.Pin 184693 334 238),(Stq.Pin 184624 316 82),(Stq.Pin 184618 219 587));
((Stq.Pin 184697 339 334),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184699 343 170),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184700 346 182),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184702 348 272),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184902 322 772),(Stq.Pin 184783 316 83),(Stq.Pin 184782 220 2));
((Stq.Pin 184908 325 220),(Stq.Pin 184795 316 85),(Stq.Pin 184794 220 4));
((Stq.Pin 184914 329 495),(Stq.Pin 184807 316 87),(Stq.Pin 184803 220 6));
((Stq.Pin 184921 334 240),(Stq.Pin 184825 316 89),(Stq.Pin 184817 220 8));
((Stq.Pin 184927 339 336),(Stq.Pin 184842 316 91),(Stq.Pin 184841 220 10));
((Stq.Pin 184933 343 172),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184938 346 184),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184946 348 274),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 185275 322 774),(Stq.Pin 185092 316 92),(Stq.Pin 185091 220 411));
((Stq.Pin 185278 325 222),(Stq.Pin 185113 316 94),(Stq.Pin 185107 220 413));
((Stq.Pin 185280 329 497),(Stq.Pin 185148 316 96),(Stq.Pin 185140 220 415));
((Stq.Pin 185289 334 242),(Stq.Pin 185176 316 98),(Stq.Pin 185171 220 417));
((Stq.Pin 185298 339 338),(Stq.Pin 185207 316 100),(Stq.Pin 185201 220 419));
((Stq.Pin 185307 343 174),(Stq.Pin 185227 316 102),(Stq.Pin 185225 220 421));
((Stq.Pin 185316 346 186),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 185320 348 276),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 185688 322 776),(Stq.Pin 185442 316 103),(Stq.Pin 185436 220 822));
((Stq.Pin 185694 325 224),(Stq.Pin 185499 316 105),(Stq.Pin 185489 220 824));
((Stq.Pin 185698 329 499),(Stq.Pin 185533 316 107),(Stq.Pin 185526 220 826));
((Stq.Pin 185704 334 244),(Stq.Pin 185561 316 109),(Stq.Pin 185557 220 828));
((Stq.Pin 185711 339 340),(Stq.Pin 185592 316 111),(Stq.Pin 185586 220 830));
((Stq.Pin 185712 343 176),(Stq.Pin 185621 316 113),(Stq.Pin 185616 220 832));
((Stq.Pin 185713 346 188),(Stq.Pin 185652 316 115),(Stq.Pin 185647 220 834));
((Stq.Pin 185714 348 278),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 185842 322 778),(Stq.Pin 185733 316 116),(Stq.Pin 185732 221 261));
((Stq.Pin 185847 325 226),(Stq.Pin 185737 316 118),(Stq.Pin 185736 221 263));
((Stq.Pin 185854 329 501),(Stq.Pin 185741 316 120),(Stq.Pin 185740 221 265));
((Stq.Pin 185864 334 246),(Stq.Pin 185745 316 122),(Stq.Pin 185744 221 267));
((Stq.Pin 185873 339 342),(Stq.Pin 185749 316 124),(Stq.Pin 185748 221 269));
((Stq.Pin 185879 343 178),(Stq.Pin 185753 316 126),(Stq.Pin 185752 221 271));
((Stq.Pin 185885 346 190),(Stq.Pin 185758 316 128),(Stq.Pin 185757 221 273));
((Stq.Pin 185897 348 280),(Stq.Pin 185795 316 130),(Stq.Pin 185785 221 275));
((Stq.Pin 183795 316 67),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 183800 322 765),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 183803 325 213),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 183807 329 488),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 183812 334 233),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 183818 339 329),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 183825 343 165),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 183830 346 177),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184048 322 767),(Stq.Pin 183942 316 69),(Stq.Pin 183934 218 793));
((Stq.Pin 184055 325 215),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184057 329 490),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184064 334 235),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184066 339 331),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184071 343 167),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184074 346 179),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184078 348 269),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184374 322 769),(Stq.Pin 184145 316 72),(Stq.Pin 184139 219 177));
((Stq.Pin 184381 325 217),(Stq.Pin 184190 316 74),(Stq.Pin 184183 219 179));
((Stq.Pin 184386 329 492),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184392 334 237),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184398 339 333),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184404 343 169),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184410 346 181),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184416 348 271),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184720 322 771),(Stq.Pin 184525 316 77),(Stq.Pin 184516 219 582));
((Stq.Pin 184722 325 219),(Stq.Pin 184565 316 79),(Stq.Pin 184559 219 584));
((Stq.Pin 184724 329 494),(Stq.Pin 184607 316 81),(Stq.Pin 184601 219 586));
((Stq.Pin 184726 334 239),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184731 339 335),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184739 343 171),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184744 346 183),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184747 348 273),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184968 322 773),(Stq.Pin 184788 316 84),(Stq.Pin 184784 220 3));
((Stq.Pin 184973 325 221),(Stq.Pin 184797 316 86),(Stq.Pin 184796 220 5));
((Stq.Pin 184979 329 496),(Stq.Pin 184815 316 88),(Stq.Pin 184814 220 7));
((Stq.Pin 184987 334 241),(Stq.Pin 184828 316 90),(Stq.Pin 184827 220 9));
((Stq.Pin 184993 339 337),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 184998 343 173),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 185003 346 185),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 185012 348 275),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 185337 322 775),(Stq.Pin 185097 316 93),(Stq.Pin 185093 220 412));
((Stq.Pin 185338 325 223),(Stq.Pin 185130 316 95),(Stq.Pin 185120 220 414));
((Stq.Pin 185340 329 498),(Stq.Pin 185160 316 97),(Stq.Pin 185154 220 416));
((Stq.Pin 185350 334 243),(Stq.Pin 185193 316 99),(Stq.Pin 185189 220 418));
((Stq.Pin 185356 339 339),(Stq.Pin 185218 316 101),(Stq.Pin 185217 220 420));
((Stq.Pin 185361 343 175),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 185362 346 187),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 185363 348 277),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 185715 322 777),(Stq.Pin 185474 316 104),(Stq.Pin 185463 220 823));
((Stq.Pin 185716 325 225),(Stq.Pin 185517 316 106),(Stq.Pin 185512 220 825));
((Stq.Pin 185717 329 500),(Stq.Pin 185547 316 108),(Stq.Pin 185542 220 827));
((Stq.Pin 185718 334 245),(Stq.Pin 185577 316 110),(Stq.Pin 185571 220 829));
((Stq.Pin 185719 339 341),(Stq.Pin 185606 316 112),(Stq.Pin 185602 220 831));
((Stq.Pin 185720 343 177),(Stq.Pin 185637 316 114),(Stq.Pin 185630 220 833));
((Stq.Pin 185721 346 189),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 185722 348 279),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0));
((Stq.Pin 185934 322 779),(Stq.Pin 185735 316 117),(Stq.Pin 185734 221 262));
((Stq.Pin 185939 325 227),(Stq.Pin 185739 316 119),(Stq.Pin 185738 221 264));
((Stq.Pin 185946 329 502),(Stq.Pin 185743 316 121),(Stq.Pin 185742 221 266));
((Stq.Pin 185957 334 247),(Stq.Pin 185747 316 123),(Stq.Pin 185746 221 268));
((Stq.Pin 185966 339 343),(Stq.Pin 185751 316 125),(Stq.Pin 185750 221 270));
((Stq.Pin 185971 343 179),(Stq.Pin 185755 316 127),(Stq.Pin 185754 221 272));
((Stq.Pin 185978 346 191),(Stq.Pin 185767 316 129),(Stq.Pin 185759 221 274));
((Stq.Pin 185989 348 281),(Stq.Pin 0 0 0),(Stq.Pin 0 0 0))].
Definition ps:=[218;219;220;221;316;322;325;329;334;339;343;346;348]%nat.
Definition z:=Stq.Pin 0 0 0.
Definition pins (inc:bool) i j:= nth ((if inc then 0 else 64)+8*i+j) nets (z,z,z).
Definition acc u i j:=fst (fst (pins u i j)).
Definition hit u i j:=snd (fst (pins u i j)).
Definition cmp u i j:=snd (pins u i j).
Definition arg (u:bool) j:=if u then Prf.operand j else old j.
Definition live j:=tap_expr 1 (Dest.live j).
Definition compare u i j:=VExprBinOp VBinEq (tap_expr 7 (arg u j)) (tap_expr 7 (old i)).
Definition gate u i j:=VExprBinOp VBinBAnd (live j) (node (Stq.id (cmp u i j))).
Definition term u i j:=if Nat.ltb j (S i) then join 4 1 (RV.lit 3 0)
 (if u || negb (Nat.eqb j i) then node (Stq.id (hit u i j)) else live j) else RV.lit 4 0.
Definition partial u i n:=match n with O=>RV.lit 4 0|S j=>node (Stq.id (acc u i j)) end.
Definition line rs p y:=ExLoadAgCheck.lineb (get rs) p 1 false y.
Definition check rs u i j:=
 matches rs (Stq.pg (acc u i j),Stq.ix (acc u i j)) (Stq.id (acc u i j)) 4 (partial u i j) (term u i j) &&
 (if Nat.ltb j (S i) && (u || negb (Nat.eqb j i)) then
 line rs (cmp u i j) (compare u i j) && line rs (hit u i j) (gate u i j) else true).
Definition valid rs u := forallb (fun i=>forallb (check rs u i) (seq 0 8)) (seq 0 8).
Lemma checked : forallb (valid (pages ps)) [true;false]=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque pages get nets.
Lemma cells_ok u i j : (i<8)%nat -> (j<8)%nat ->
 row_at cells (Stq.pg (acc u i j)) (Stq.ix (acc u i j))=Some (assignment (Stq.id (acc u i j)) 4
  (VExprBinOp VBinAdd (partial u i j) (term u i j))) /\
 (Nat.ltb j (S i) && (u || negb (Nat.eqb j i))=true ->
 row_at cells (Stq.pg (cmp u i j)) (Stq.ix (cmp u i j))=Some (assignment (Stq.id (cmp u i j)) 1 (compare u i j)) /\
 row_at cells (Stq.pg (hit u i j)) (Stq.ix (hit u i j))=Some (assignment (Stq.id (hit u i j)) 1 (gate u i j))).
Proof.
 intros I J. pose proof (proj1 (forallb_forall _ _) checked u ltac:(destruct u;cbn;auto)) as C.
 unfold valid in C. pose proof (proj1 (forallb_forall _ _) C i ltac:(apply in_seq;lia)) as D.
 pose proof (proj1 (forallb_forall _ _) D j ltac:(apply in_seq;lia)) as T.
 unfold check in T. apply andb_true_iff in T as [A B]. split.
 - exact (MatchExtract.lookup _ _ _ _ (matches_ok _ _ _ _ _ _ A)).
 - intro E. rewrite E in B. apply andb_true_iff in B as [Y Z]. split.
   + exact (MatchExtract.lookup _ _ _ _ (ExLoadAgCheck.line_ok _ _ _ _ _ Y)).
   + exact (MatchExtract.lookup _ _ _ _ (ExLoadAgCheck.line_ok _ _ _ _ _ Z)).
Qed.
Definition ref st u v j:= Reclaim.enabled st j && (pick st 7 (arg u j)=?v).
Lemma old_ok i:(i<8)%nat -> proper 7 (old i).
Proof. do 8 (destruct i;[intro;split;[vm_compute;auto|cbn;lia]|]);lia. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma live_ok j:(j<8)%nat -> ev d st (live j)=value 1 (Z.b2z (Reclaim.enabled st j)).
Proof.
 intro J. rewrite <-(Reclaim.permission d st H _ J).
 exact (RobFlags.bit_at _ _ H _ (proj1 (proj2 (proj2 (DestTrace.verified _ J))))).
Qed.
Lemma test u i j:(i<8)%nat -> (j<8)%nat -> Nat.ltb j (S i) && (u || negb (Nat.eqb j i))=true ->
 ev d st (node (Stq.id (hit u i j)))=value 1 (Z.b2z (ref st u (pick st 7 (old i)) j)).
Proof.
 intros I J D. destruct (proj2 (cells_ok u _ _ I J) D) as [A B].
 assert (T:proper 7 (arg u j)) by (destruct u;[exact (proj1 (Prf.checked j J))|apply old_ok;assumption]).
 destruct (good_tap d st H 7 _ ltac:(lia) T) as [X E].
 destruct (good_tap d st H 7 _ ltac:(lia) (old_ok i I)) as [Y F].
 set (x:=pick st 7 (arg u j)) in *. set (y:=pick st 7 (old i)) in *.
 assert (R:PhysicalGuard.read d st (Stq.id (cmp u i j)) (x=?y)).
 { apply (compute _ _ H _ _ _ _ _ _ A).
   unfold compare,ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E,F. rewrite E,F.
   change (value 1 (Z.land ((Z.b2z ((x mod 2^7) =? (y mod 2^7)) mod 2) mod 2) 1)
          = value 1 (Z.b2z (x =? y))).
   rewrite (Z.mod_small _ _ X), (Z.mod_small _ _ Y). destruct (x =? y);reflexivity. }
 pose proof (live_ok _ J) as L.
 apply (compute _ _ H _ _ _ _ _ _ B).
 unfold gate,ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in L. rewrite L.
 unfold node. cbn [evalExpr]. unfold PhysicalGuard.read in R. rewrite R.
 unfold ref. fold x. destruct (Reclaim.enabled st j),(x=?y);reflexivity.
Qed.
Lemma widen w n e x :0<w -> 0<n<2^32 -> good d st n e x ->
 ev d st (join (w+n) n (RV.lit w 0) e)=value (w+n) x.
Proof.
 intros W N [Y E]. pose proof (join_value d st w n (RV.lit w 0) e 0 x W N eq_refl E) as J.
 rewrite (Done.joined w n 0 x W (proj1 N) ltac:(split;[lia|apply Z.pow_pos_nonneg;lia]) Y),Z.mul_0_l,Z.add_0_l in J. exact J.
Qed.
Definition firing u i :=ref st u (pick st 7 (old i)).
Definition total u i:=RobTally.tally (firing u i).
Lemma pulse u i j:(i<8)%nat -> (j<8)%nat ->
 ev d st (term u i j)=value 4 (if Nat.ltb j (S i) then Z.b2z (firing u i j) else 0).
Proof.
 intros I J. unfold term. destruct (Nat.ltb j (S i)) eqn:K; [|reflexivity].
 apply (widen 3 1 _ _ ltac:(lia) ltac:(lia)). split;[destruct (firing _ _ _);cbn;lia|].
 destruct (u || negb (Nat.eqb j i)) eqn:D.
 - exact (test u _ _ I J ltac:(rewrite K,D;reflexivity)).
 - apply orb_false_iff in D as [-> D]. apply negb_false_iff,Nat.eqb_eq in D. subst j.
   unfold firing,ref,arg. rewrite Z.eqb_refl,andb_true_r. exact (live_ok _ I).
Qed.
Lemma counted u i n:(i<8)%nat -> (n<=8)%nat ->
 good d st 4 (partial u i n) (total u i (Nat.min n (S i))).
Proof.
 intro I. induction n as [|n IH];intro N;[split;[cbn [Nat.min];unfold total;cbn [RobTally.tally];lia|reflexivity]|].
 destruct (IH ltac:(lia)) as [X A].
 pose proof (pulse u i n I N) as V.
 assert (K:0<=total u i (Nat.min (S n) (S i))<2^4).
 { pose proof (RobTally.range (firing u i) (Nat.min (S n) (S i))). unfold total. lia. }
 split;[exact K|]. apply (compute _ _ H _ _ _ _ _ _ (proj1 (cells_ok u i n I N))).
 apply Pack.resize_same;[lia|exact K|]. unfold ev. cbn [evalExpr]. unfold ev in A,V. rewrite A,V.
 set (x:=total u i (Nat.min n (S i))) in *. set (y:=if Nat.ltb n (S i) then Z.b2z (firing u i n) else 0).
 assert (Y:0<=y<2^4) by (unfold y;destruct (Nat.ltb n (S i)),(firing u i n);cbn;lia).
 change (value 4 (x mod 2^4 + y mod 2^4)=value 4 (total u i (Nat.min (S n) (S i)))).
 rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). unfold x,y,total.
 destruct (Nat.ltb n (S i)) eqn:D.
 - apply Nat.ltb_lt in D. rewrite !Nat.min_l by lia. reflexivity.
 - apply Nat.ltb_ge in D. rewrite !Nat.min_r by lia. now rewrite Z.add_0_r.
Qed.
Lemma complete u i:(i<8)%nat ->
 word st (Stq.id (acc u i 7))=total u i (S i).
Proof.
 intro I. destruct (counted u i 8 I ltac:(lia)) as [_ A]. rewrite Nat.min_r in A by lia.
 change (rd d st (Stq.id (acc u i 7))=value 4 (total u i (S i))) in A.
 rewrite Frame.read_eq in A by exact (proj1 (Frame.lookup _ _ H _ _ _ (proj1 (cells_ok u i 7 I ltac:(lia))))).
 unfold word. rewrite A. reflexivity.
Qed.
End Run.
End StateNextCount.
