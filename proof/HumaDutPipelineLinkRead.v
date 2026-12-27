From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaNative HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero.
Import Bus ReadZero.
From Huma Require Import HumaDutFtqPcIndex.
Import FtqPcIndex.
From Huma Require Import HumaDutStqPack.
Import StqPack.
From Huma Require Import HumaDutPclenBank.
Import PclenBank.
From Huma Require Import HumaDutPclenRead HumaDutNpcDeepIndex.
From Huma Require Import HumaDutResult HumaDutResultCheck.
Module PipelineLinkRead.
Definition ports:=[
 (Port (L 129013 2 330) (L 129020 17 309) (L 128705 17 308) (L 128714 67 434) (L 128723 102 773) 362642 338,(L 128724 107 162));
 (Port (L 129050 2 542) (L 129052 17 417) (L 128738 17 416) (L 128746 67 454) (L 128757 103 11) 362644 340,(L 128766 107 241));
 (Port (L 129059 2 760) (L 129060 18 107) (L 128794 18 106) (L 128803 67 474) (L 128810 103 44) 362646 342,(L 128817 107 275));
 (Port (L 129089 2 984) (L 129095 19 8) (L 128840 19 7) (L 128844 67 494) (L 128848 103 74) 362648 344,(L 128854 107 306));
 (Port (L 129130 2 1214) (L 129136 19 116) (L 128870 19 115) (L 128872 67 514) (L 128873 103 101) 362650 346,(L 128874 107 334));
 (Port (L 129160 3 50) (L 129161 20 23) (L 128891 20 22) (L 128897 67 534) (L 128899 103 125) 362652 348,(L 128901 107 359));
 (Port (L 129167 3 292) (L 129168 20 131) (L 128926 20 130) (L 128936 67 554) (L 128946 103 146) 362654 350,(L 128957 107 381));
 (Port (L 129184 3 539) (L 129185 21 37) (L 128982 21 36) (L 128989 67 573) (L 128997 103 164) 362656 352,(L 129003 107 394))].
Definition pair i:=nth i ports (hd (Port (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) 0 0,L 0 0 0) ports).
Definition tag i n:=let k:=if n=?6 then 256309 else 256311 in let a:=k+29*Z.of_nat i in
 Tap a n None 863 (Z.to_nat (a-256082)).
Lemma ready i : (i<8)%nat -> forall n,n=3 \/ n=6 -> proper n (tag i n).
Proof. intros I n [->| ->];do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Local Definition plan := map (fun x => existsb (Nat.eqb x) [2%nat;3%nat;17%nat;18%nat;19%nat;20%nat;21%nat;67%nat;102%nat;103%nat;107%nat]) (seq 0 108).
Local Definition drv f r := ResultCheck.drives_b f (Result.P (id r) (ReadZero.page r) (idx r)).
Local Lemma drv_ok ps r w e : drv (ResultCheck.cache ps) r w e=true -> drives r w e.
Proof. exact (ResultCheck.drives_ok ps (Result.P (id r) (ReadZero.page r) (idx r)) w e). Qed.
Local Definition verify f i :=
 let p:=fst (pair i) in
 drv f (index p) (6+1) (NpcDeepIndex.inv (tag i) 6) &&
 drv f (raw p) 8 (shift 6 8 (StqPack.expr array) p) &&
 drv f (mid p) 8 (VExprCond (op (allowed p)) (op (raw p)) (VExprId (fill p))) &&
 drv f (result p) 8 (VExprCond (upper (id (index p)) 6) (op (mid p)) (VExprId (fill p+1))) &&
 drv f (snd (pair i)) 1 (PclenRead.extract (op (result p)) (tap_expr 3 (tag i 3))).
Local Lemma tested : (let f:=ResultCheck.cache plan in forallb (verify f) (seq 0 8))=true.
Proof. vm_compute. reflexivity. Qed.
Local Lemma allow i : (i<8)%nat -> let p:=fst (pair i) in drives (allowed p) 1 (bound (id (index p)) 6).
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Local Definition page0 := match nth_error inputs 0 with
 | Some p => RV.decode p | _ => None end.
Local Definition is_input (rs:option (list RV.equation)) f n :=
 match rs with Some rows => match nth_error rows n with
 | Some (RV.Eqn k _ _ None _) => k =? f | _ => false end | _ => false end.
Local Lemma is_input_ok f n : is_input page0 f n = true -> input_at f 0 n.
Proof.
 unfold is_input,page0,input_at,row_at.
 destruct (nth_error inputs 0) as [p|];try discriminate.
 destruct (RV.decode p) as [rows|];try discriminate.
 destruct (nth_error rows n) as [[k w r [a|] e]|];try discriminate. apply Z.eqb_eq.
Qed.
Local Definition check rs i := let p:=fst (pair i) in
 is_input rs (fill p) (pos p) && is_input rs (fill p+1) (S (pos p)).
Local Lemma fills : (let rs:=page0 in forallb (check rs) (seq 0 8))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma wired i : (i<8)%nat ->
 NpcDeepIndex.wired (tag i) 6 8 (StqPack.expr array) (fst (pair i)) /\
 drives (snd (pair i)) 1 (PclenRead.extract (op (result (fst (pair i)))) (tap_expr 3 (tag i 3))).
Proof.
 intro I. pose proof tested as T. apply forallb_forall with (x:=i) in T; [|apply in_seq;lia].
 unfold verify in T. repeat rewrite andb_true_iff in T.
 destruct T as [[[[A C] D] E] F]. pose proof fills as P.
 apply forallb_forall with (x:=i) in P; [|apply in_seq;lia].
 apply andb_prop in P as [G H].
 exact (conj (conj (drv_ok _ _ _ _ A) (conj (allow i I) (conj (drv_ok _ _ _ _ C)
   (conj (drv_ok _ _ _ _ D) (conj (drv_ok _ _ _ _ E)
   (conj (is_input_ok _ _ G) (is_input_ok _ _ H))))))) (drv_ok _ _ _ _ F)).
Qed.
Local Opaque array.
Theorem read d st i : observed d st -> routed d st -> (i<8)%nat ->
 let q:=NpcDeepIndex.addr (tag i) st 6 in let l:=NpcDeepIndex.addr (tag i) st 3 in
 0<=q<64 /\ 0<=l<8 /\
 word st (id (snd (pair i))) = PclenRead.lane_bit (PclenRead.row st q) l.
Proof.
 intros H U I q l. destruct (wired _ I) as [W D].
 pose proof (NpcDeepIndex.address (tag i) d st H (ready i I) 6 (or_intror eq_refl)) as A.
 pose proof (good_tap d st H 3 _ ltac:(lia) (ready i I 3 (or_introl eq_refl))) as B.
 change (0<=q<64) in A. split;[exact A|]. split;[exact (proj1 B)|].
 assert (Bound:0<=item st q<2^8) by (apply Z.mod_pos_bound;lia).
 pose proof (NpcDeepIndex.access (tag i) d st H (ready i I) 6 8 (StqPack.expr array) _ (item st q)
   (or_intror eq_refl) ltac:(lia) W U Bound (fun Q=>array_shift d st H _ _ A Q)) as E.
 pose proof (compute _ _ H _ _ _ _ _ _ D (PclenRead.shift_bit _ _ _ _ _ _ E B)) as R.
 rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ D))) in R.
 rewrite selected in R by exact A. unfold word at 1. rewrite R. reflexivity.
Qed.
End PipelineLinkRead.
