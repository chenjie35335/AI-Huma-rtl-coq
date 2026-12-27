From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutNpcDeepJalIbArray HumaDutMatchFtqLogic HumaDutMatchFtq.
Import MatchFtqBus NpcDeepJalIbArray.
From Huma Require Import HumaDutResult HumaDutResultCheck.
Module NpcDeepJalIbRead.
Record pins:=Pins {addr:link;neg:link;okpin:link;raw:link;mid:link;outpin:link;z:Z;n:nat}.
Definition ports:=[
Pins (L 125084 13 436) (L 125085 57 81) (L 125094 95 599) (L 125103 95 600) (L 125109 105 148) (L 125111 109 938) 362626 322;
Pins (L 125121 13 437) (L 125129 57 82) (L 125139 95 601) (L 125149 95 602) (L 125159 105 149) (L 125170 109 939) 362628 324;
Pins (L 125188 13 438) (L 125197 57 83) (L 125204 95 603) (L 125211 95 604) (L 125217 105 150) (L 125227 109 940) 362630 326;
Pins (L 125239 13 439) (L 125242 57 84) (L 125251 95 605) (L 125259 96 0) (L 125264 105 151) (L 125266 109 941) 362632 328;
Pins (L 125268 13 440) (L 125269 57 85) (L 125275 96 1) (L 125284 96 2) (L 125293 105 152) (L 125294 109 942) 362634 330;
Pins (L 125301 13 441) (L 125311 57 86) (L 125319 96 3) (L 125330 96 4) (L 125339 105 153) (L 125350 109 943) 362636 332;
Pins (L 125369 13 442) (L 125378 57 87) (L 125385 96 5) (L 125392 96 6) (L 125399 105 154) (L 125407 109 944) 362638 334;
Pins (L 125421 13 443) (L 125425 57 88) (L 125431 96 7) (L 125441 96 8) (L 125447 105 155) (L 125449 109 945) 362640 336
].
Definition pins_at i:=nth i ports (hd (Pins (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) 0 0) ports).
Definition inverse a:=VExprUniOp VUniNeg (RV.resize 7 (join 7 6 (RV.lit 1 0) (node a))).
Definition wired p:=let h:=id (neg p) in
 atwidth (addr p) 6 /\ drives (neg p) 7 (inverse (id (addr p))) /\
 drives (okpin p) 1 (bound h 6) /\ drives (raw p) 43 (port h) /\
 drives (mid p) 43 (VExprCond (op (okpin p)) (op (raw p)) (node (z p))) /\
 drives (outpin p) 43 (VExprCond (upper h 6) (op (mid p)) (node (z p+1))) /\
 input_at (z p) 0 (n p) /\ input_at (z p+1) 0 (S(n p)).
Local Definition cvt l:=Result.P (id l) (ReadZero.page l) (idx l).
Local Definition check f p:=let h:=id (neg p) in
 ResultCheck.atw_b f (cvt (addr p)) 6 && ResultCheck.drives_b f (cvt (neg p)) 7 (inverse (id (addr p))) &&
 ResultCheck.drives_b f (cvt (raw p)) 43 (port h) &&
 ResultCheck.drives_b f (cvt (mid p)) 43 (VExprCond (op (okpin p)) (op (raw p)) (node (z p))) &&
 ResultCheck.drives_b f (cvt (outpin p)) 43 (VExprCond (upper h 6) (op (mid p)) (node (z p+1))) .
Local Definition mask := Eval vm_compute in
 let xs:=[0;13;57;95;96;105;109]%nat in let zs:=map Z.of_nat xs in
 map (fun n=>existsb (Z.eqb (Z.of_nat n)) zs) (seq 0 (S (fold_right Nat.max O xs))).
Local Lemma wiring p : check (ResultCheck.cache mask) p=true ->
 drives (okpin p) 1 (bound (id (neg p)) 6) /\ input_at (z p) 0 (n p) /\ input_at (z p+1) 0 (S(n p)) -> wired p.
Proof.
 unfold check,wired. cbv zeta. intros E [C U].
 apply andb_prop in E as [E G]. apply andb_prop in E as [E F].
 apply andb_prop in E as [E D].
 apply andb_prop in E as [A B].
 exact (conj (ResultCheck.atw_ok _ _ _ A) (conj (ResultCheck.drives_ok _ _ _ _ B)
   (conj C (conj (ResultCheck.drives_ok _ _ _ _ D)
    (conj (ResultCheck.drives_ok _ _ _ _ F) (conj (ResultCheck.drives_ok _ _ _ _ G) U)))))).
Qed.
Local Lemma checks : (let f:=ResultCheck.cache mask in forallb (fun i=>check f (pins_at i)) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma connections i:(i<8)%nat -> wired (pins_at i).
Proof.
 intro I. apply wiring.
 - pose proof checks as C. cbv zeta in C.
   exact (proj1 (forallb_forall _ _) C i (proj2 (in_seq 8 0 i) ltac:(lia))).
 - do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia.
Qed.
Local Opaque array.
Definition head st i:=word st (id (addr (pins_at i))).
Definition source i:=id (outpin (pins_at i)).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma invert k x : 0<=x<64 -> rd d st k = value 6 x ->
  E (RV.resize 7 (inverse k)) = value 7 (127-x).
Proof.
  intros X A. unfold ev,inverse,join,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
  assert (K:x=Z.of_nat (Z.to_nat x)) by lia.
  rewrite K. remember (Z.to_nat x) as i. do 64 (destruct i;[reflexivity|]);lia.
Qed.
Lemma array_shift k q :
  0 <= q < 64 -> E (low k 6) = value 6 (63-q) ->
  E (RV.resize 43 (port k)) = value 43 (item st q).
Proof.
  intros Q L. pose proof (evaluate _ _ _ H registers) as A. rewrite total in A.
  unfold ev,RV.resize,RV.cast,port in *. cbn [evalExpr sfbits]. rewrite A,L.
  change (Sret (HMapBits (szBAnd
    (Build_SZ (Z.shiftr (pack st array mod 2^2752)
      ((((63-q) mod 2^6)*43) mod 2^32) mod 2^43) 43 false)
    (Build_SZ (2^43-1) 43 false))) = value 43 (item st q)).
  rewrite (Z.mod_small (63-q) (2^6) ltac:(lia)),(Z.mod_small ((63-q)*43) (2^32) ltac:(lia)).
  rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
Lemma read i : routed d st -> (i<8)%nat ->
  0<=head st i<64 /\ word st (source i)=item st (head st i).
Proof.
  intros U B. destruct (connections i B) as (A&I&C&X&M&Y&T&F).
  destruct (PhysicalPc.get d st H _ _ _ _ A) as [R W].
  change (0<=head st i<64) in R. split;[exact R|].
  pose proof (compute _ _ H _ _ _ _ _ _ I (invert _ _ R W)) as D.
  destruct (FtqPcIndex.valid d st _ 6 _ (or_intror eq_refl) R D) as [Q [G L]].
  pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
  pose proof (compute _ _ H _ _ _ _ _ _ X (array_shift _ _ R Q)) as Raw.
  assert (V:0<=item st (head st i)<2^43) by (apply Z.mod_pos_bound;lia).
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) V K Raw (U _ _ _ T)) as Mid.
  exact (same d st (source i) 43 _ (conj V (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) V G Mid (U _ _ _ F)))).
Qed.
End Run.
End NpcDeepJalIbRead.
