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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
From Huma Require Import HumaDutExDiv HumaDiv HumaDutArbBus.
From Huma Require Import HumaDivStep HumaDutExDivSign HumaDutStqWrite.
From Huma Require Import HumaDutExDivStep.
Module ExDivClock.
Import ExDiv ExDivSign ExDivStep.
Record chain := Chain { x0:link; q0:link; y0:link; first:iter; second:iter; enable:link;
  r_next:link; q_next:link; r_in:link; q_in:link }.
Definition y st k := word st (id (y0 k)).
Definition pair st k := (word st (id (x0 k)),word st (id (q0 k))).
Definition append k := join 32 2 (cut (q0 k) 32 0 30)
  (join 2 1 (op (fit (first k))) (op (fit (second k)))).
Definition valid c p k :=
 rows (x0 k) (q0 k) (y0 k) 31 (first k) /\
 rows (rem (first k)) (q0 k) (y0 k) 30 (second k) /\
 atwidth (accept c) 1 /\ atwidth (run c) 1 /\ atwidth (q p) 32 /\ atwidth (r p) 32 /\
 drives (enable k) 1 (VExprBinOp VBinLOr (op (accept c)) (op (run c))) /\
 drives (r_next k) 32 (VExprCond (op (enable k)) (op (rem (second k))) (op (r p))) /\
 drives (q_next k) 32 (VExprCond (op (enable k)) (append k) (op (q p))) /\
 drives (r_in k) 32 (keep 32 (op (r_next k))) /\
 drives (q_in k) 32 (keep 32 (op (q_next k))) /\
 saves (r p) 32 (r_in k) /\ saves (q p) 32 (q_in k).
Definition chain0 := Chain
 (L 56848 325 128)
 (L 56849 325 129)
 (L 56860 325 131)
 (Iter (L 56850 329 397)
 (L 56851 329 398)
 (L 56852 333 397))
 (Iter (L 56853 339 158)
 (L 56854 339 159)
 (L 56855 343 10))
 (L 56858 325 130)
 (L 56857 346 57)
 (L 56859 343 9)
 (L 323972 348 235)
 (L 323971 346 56).
Lemma checked0 : valid lane0 path0 chain0.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition chain1 := Chain
 (L 56926 325 151)
 (L 56927 325 152)
 (L 56938 325 154)
 (Iter (L 56929 329 418)
 (L 56930 329 419)
 (L 56931 334 3))
 (Iter (L 56932 339 163)
 (L 56933 339 164)
 (L 56934 343 15))
 (L 56936 325 153)
 (L 56935 346 60)
 (L 56937 343 14)
 (L 323911 348 238)
 (L 323910 346 59).
Lemma checked1 : valid lane1 path1 chain1.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma guarded after l m k gate a z b :
 DutEdge.updates d st after -> rd d st 2 = value 1 1 ->
 atwidth l 32 -> saves l 32 m -> drives m 32 (keep 32 (op k)) ->
 drives k 32 (VExprCond (op gate) a (op l)) ->
 PhysicalGuard.read d st (id gate) b -> Select.good d st 32 a z ->
 word after (id l) = if b then z else word st (id l).
Proof.
 intros U R W S M K G X.
 destruct (mux d st H _ _ _ 32 _ _ _ _ _ _ K ltac:(lia) G X
   (PhysicalPc.get _ _ H _ _ _ _ W)) as [B E].
 exact (capture_reset d st H after true _ _ _ k _ U R S M ltac:(lia) B E).
Qed.
Theorem clock c p k after : valid c p k -> DutEdge.updates d st after -> rd d st 2 = value 1 1 ->
 if sel st (accept c) || sel st (run c)
 then NativeDivision.edges 1 (y st k) (pair st k) (data after p)
 else data after p = data st p.
Proof.
 intros (A & B & E & R & Q & P & G & N & M & D & V & S & T) U Reset.
 destruct (stages _ _ H _ _ _ _ _ A) as [F X].
 destruct (stages _ _ H _ _ _ _ _ B) as [J L].
 pose proof (disj _ _ H _ _ _ _ _ G (tap_bit _ _ H _ _ _ E) (tap_bit _ _ H _ _ _ R)) as On.
 destruct A as (X0 & Q0 & Y0 & _). destruct B as (_ & _ & _ & _ & _ & _ & HO).
 pose proof (guarded after _ _ _ _ _ _ _ U Reset P S D N On
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ HO))) as RR.
 pose proof (join_value d st 1 1 (op (fit (first k))) (op (fit (second k)))
   (Z.b2z (fits st (x0 k) (q0 k) (y0 k) 31)) (Z.b2z (fits st (rem (first k)) (q0 k) (y0 k) 30))
   ltac:(lia) ltac:(lia) F J) as FB.
 destruct (field d st H _ 32 0 30 Q0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [_ Z0].
 rewrite StqWrite.cut_zero in Z0 by lia.
 pose proof (join_value d st 30 2 _ _ _ _ ltac:(lia) ltac:(lia) Z0 FB) as Z1.
 pose proof (guarded after _ _ _ _ _ _ _ U Reset Q T V M On (conj (ArbBus.range _ _ 30 2 ltac:(lia) ltac:(lia)) Z1)) as QQ.
 unfold data,value32,sel. rewrite RR,QQ.
 destruct (flag st (id (accept c)) || flag st (id (run c)));[|reflexivity].
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ X0)) as WX.
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ Q0)) as WQ.
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ Y0)) as WY.
 apply (proj2 (NativeDivision.edges_iff 1 (y st k) (pair st k) _ WY (conj WX WQ))).
 cbn [Divider.run]. unfold pair,y. rewrite (two_steps _ _ _ _ _ WQ X),L. reflexivity.
Qed.
End Circuit.
End ExDivClock.
