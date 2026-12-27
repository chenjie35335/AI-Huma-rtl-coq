From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaNativeSweep HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.

From Huma Require Import HumaDutArbBus.
(* The actual MExtension multiplexers from CheckerWithAction.sv, lines
   5171-5174, 5277, 5380-5381, 5484, in the joined generated netlist. *)
From Stdlib Require Import FSets.FMapPositive.

From Huma Require Import HumaDutExDivZero.
From Huma Require Import HumaDutExDivShape.
From Huma Require Import HumaDutExDivSound.
Module PipelineDcwCone.
Import ExDivZero ArbBus ExDivShape.
Definition agrees st (f:list (Z*Z)) b := forall k i, In (k,i) f -> Z.testbit (Bus.word st k) i=b.
Definition has f k i:=existsb (fun x=>(fst x=?k)&&(snd x=?i)) f.
Fixpoint seen c f b i := match b with
 | Zero _ => negb c
 | Wire _ t => has f (key t) (i + match offset t with Some o=>o|_=>0 end)
 | Cat x y => if i <? width y then seen c f y i else seen c f x (i-width y)
 end.
Lemma seen_ok c st f b i: agrees st f c -> valid b -> 0<=i<width b -> seen c f b i=true ->
 Z.testbit (val st b) i=c.
Proof.
 intro H. revert i. induction b as [n|n t|l X r Y];intros i V I E;cbn [seen] in E;cbn [val].
 - rewrite Z.bits_0. destruct c;[discriminate|reflexivity].
 - unfold has in E. apply existsb_exists in E as [[x y] [M E]]. rewrite andb_true_iff,!Z.eqb_eq in E. cbn [fst snd] in E. destruct E as [-> ->]. unfold pick. destruct (offset t) as [o|] eqn:A;[|rewrite Z.add_0_r in M;apply H;exact M].
   destruct V as [L [_ W]]. rewrite A in W. cbn [width] in I.
   rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.mod_pow2_bits_low by lia.
   rewrite <- Z.shiftr_div_pow2,Z.shiftr_spec by lia. apply H;exact M.
 - destruct V as (P & Q & U & T). cbn [width] in I. unfold parts.
   rewrite Z.lor_spec. destruct (i <? width r) eqn:D.
   + apply Z.ltb_lt in D. rewrite Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia.
     exact (Y i Q ltac:(lia) E).
   + apply Z.ltb_ge in D. rewrite Z.shiftl_spec by lia.
     rewrite (Z.mod_pow2_bits_high (val st r)),Z.mod_pow2_bits_low,orb_false_r by lia.
     exact (X (i-width r) P ltac:(lia) E).
Qed.

Inductive arm := Const (z:Z) | Tree (b:bus).
Definition arm_of m e:=match literal e with Some (_,z)=>Const z | None=>Tree (parse m e) end.
Definition shape w a:=match a with Const z=>RV.lit w z|Tree b=>expr b end.
Definition valid_arm m w a:=match a with Const z=>(0<=?z)&&(z<?2^w)|Tree b=>match_wire m w b end.
Definition matches c f i a:=match a with Const z=>Bool.eqb (Z.testbit z i) c|Tree b=>seen c f b i end.
Definition result st a:=match a with Const z=>z|Tree b=>val st b end.
Definition ib:=match nth_error inputs 2 with Some s=>RV.decode s|None=>None end.
Definition input2 n:=match ib with Some l=>nth_error l n|None=>None end.
Lemma input2_at n:row_at inputs 2 n=input2 n.
Proof. unfold input2,ib,row_at. generalize (nth_error inputs 2). intros [x|];reflexivity. Qed.
Definition harmless m w e:= match e with
 | VExprId k=> if 366873<=?k then match input2 (Z.to_nat (k-366873)) with
   | Some (RV.Eqn j _ _ None _)=>j=?k|_=>false end
   else valid_arm m w (arm_of m e) && same e (shape w (arm_of m e))
 | _=>valid_arm m w (arm_of m e) && same e (shape w (arm_of m e)) end.
Definition raw rhs:=match rhs with
 | VExprBinOp VBinBAnd (VExprCast _ (VExprCond (VExprId g) a b)) _=>(g,a,b)
 | _=>(0,node 0,node 0) end.
Definition code m (guards:list (Z*bool)) c f k i :=
 match get m k with
 | Some (_,_,RV.Eqn _ w false None rhs)=>
  let ' (g,a,b):=raw rhs in
  match find (fun t=>fst t=?g) guards with
  | Some (_,x)=>(0<=?i)&&(i<?w)&&valid_arm m w (arm_of m (if x then a else b))&&
     harmless m w (if x then b else a)&&matches c f i (arm_of m (if x then a else b))&&
     same rhs (RV.resize w (VExprCond (node g) a b))&&
     same (if x then a else b) (shape w (arm_of m (if x then a else b)))
  | None=>false end
 | _=>false end.
Definition controls d st gs:=forall g x,In (g,x) gs -> PhysicalGuard.read d st g x.
Section Circuit.
Variables (d st:State) (m:store) (gs:list (Z*bool)) (c:bool).
Hypotheses (C:consistent m) (H:observed d st) (G:controls d st gs).
Lemma operand w a:valid_arm m w a=true -> Select.good d st w (shape w a) (result st a).
Proof.
 destruct a as [z|b];cbn [valid_arm shape result].
 - rewrite andb_true_iff,Z.leb_le,Z.ltb_lt. intro T. exact (conj T eq_refl).
 - intro T. exact (proj2 (proj2 (ExDivSound.eval _ _ H _ _ _ C T))).
Qed.
Lemma bound f w a i:agrees st f c -> 0<=i<w -> valid_arm m w a=true -> matches c f i a=true ->
 Z.testbit (result st a) i=c.
Proof.
 intros F I V M. destruct a as [z|b];cbn [matches result] in *.
 - exact (proj1 (Bool.eqb_true_iff _ _) M).
 - destruct (ExDivSound.eval _ _ H _ _ _ C V) as [P [W _]]. exact (seen_ok c st f b i F P ltac:(lia) M).
Qed.
Hypothesis R0:routed d st.
Lemma inactive w e: harmless m w e=true -> exists v,ev d st e=Sret v.
Proof.
 assert (A:valid_arm m w (arm_of m e)&&same e (shape w (arm_of m e))=true -> exists v,ev d st e=Sret v).
 { intro B. apply andb_prop in B as [V Q]. rewrite (same_ok _ _ Q). eexists. exact (proj2 (operand _ _ V)). }
 destruct e as [|k| | | | | | | | | | | | | | |];try exact A.
 unfold harmless. destruct (366873<=?k);[|exact A].
 intro T. apply (R0 k 2%nat (Z.to_nat (k-366873))). unfold input_at.
 rewrite input2_at. revert T. generalize (input2 (Z.to_nat (k-366873))). intros [[j w' c' [a|] rhs]|];try discriminate.
 exact (proj1 (Z.eqb_eq _ _)).
Qed.
Lemma verify f k i:agrees st f c -> code m gs c f k i=true -> Z.testbit (Bus.word st k) i=c.
Proof.
 intros F. unfold code. destruct (get m k) as [[[p n] [j w [|] [a|] rhs]]|] eqn:E;try discriminate.
 destruct (raw rhs) as [[g a] b]. destruct (find _ gs) as [[u x]|] eqn:R;try discriminate.
 intro T. rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt in T. destruct T as [[[[[[I J] A] B] M] S] S0].
 apply find_some in R as [Y R]. cbn in R. apply Z.eqb_eq in R. subst u.
 destruct (C _ _ _ _ E) as [D Z0]. cbn [RV.lhs] in Z0. subst j. rewrite (same_ok _ _ S) in D.
 pose proof (G _ _ Y) as Guard.
 destruct (inactive _ _ B) as [u U].
 pose proof (operand _ _ A) as [W V]. rewrite <- (same_ok _ _ S0) in V.
 set (z:=result st (arm_of m (if x then a else b))) in *.
 assert (P:ev d st (VExprCond (node g) a b)=value w z).
 { unfold ev,node. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in Guard. rewrite Guard.
   destruct x;cbn beta iota in V,U;unfold ev in V,U;rewrite V,U;reflexivity. }
 pose proof (Pack.resize_same d st w _ _ ltac:(lia) W P) as U0.
 pose proof (NS.driver_value _ _ _ _ _ _ _ (Frame.drive _ _ H) D eq_refl
     (proj1 (lookup _ _ H _ _ _ D)) U0) as O.
 cbn [RV.lhs] in O. unfold Bus.word. rewrite O. exact (bound _ _ _ _ F (conj I J) A M).
Qed.
Fixpoint proof (xs:list (Z*Z)):=match xs with []=>true|(k,i)::tl=>code m gs c tl k i && proof tl end.
Lemma correct xs:proof xs=true -> agrees st xs c.
Proof.
 induction xs as [|[k i] xs IH];intros F x y Y;[contradiction|].
 apply andb_prop in F as [A B]. destruct Y as [M|M];[injection M as <- <-;exact (verify _ _ _ (IH B) A)|exact (IH B x y M)].
Qed.
End Circuit.
End PipelineDcwCone.
