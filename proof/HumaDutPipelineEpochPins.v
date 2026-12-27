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
From Huma Require Import HumaDutStore.
Import NativeStore.

From Huma Require Import HumaDutLoadCore.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutPipelineEpochArray HumaDutLdOwnerPins HumaDutStq HumaDutNpcBankCheck
 HumaDutResultCheck.
Module PipelineEpochPins.
Import ReadZero LoadLogic NpcBankCheck PipelineEpochArray.
Definition nodes:list (link*link):=[
 (L 129868 753 242,L 129872 806 232);
 (L 130281 753 247,L 130286 806 233);
 (L 130696 753 252,L 130700 806 234);
 (L 131111 753 257,L 131115 806 235);
 (L 131508 753 262,L 131512 806 236);
 (L 131912 753 267,L 131918 806 237);
 (L 132327 753 272,L 132331 806 238);
 (L 132703 753 277,L 132707 806 239);
 (L 133082 753 282,L 133087 806 240);
 (L 133481 753 287,L 133485 806 241);
 (L 133866 753 292,L 133870 806 242);
 (L 134303 753 297,L 134308 806 243);
 (L 134739 753 302,L 134744 806 244);
 (L 135138 753 307,L 135142 806 245);
 (L 135524 753 312,L 135528 806 246);
 (L 135924 753 317,L 135928 806 247);
 (L 136306 753 322,L 136310 806 248);
 (L 136738 753 327,L 136742 806 249);
 (L 137175 753 332,L 137180 806 250);
 (L 137583 753 337,L 137587 806 251);
 (L 137967 753 342,L 137971 806 252);
 (L 138365 753 347,L 138370 806 253);
 (L 138754 753 352,L 138758 806 254);
 (L 139174 753 357,L 139178 806 255);
 (L 139608 753 362,L 139612 806 256);
 (L 140020 753 367,L 140024 806 257);
 (L 140415 753 372,L 140419 806 258);
 (L 140812 753 377,L 140816 806 259);
 (L 141205 753 382,L 141209 806 260);
 (L 141610 753 387,L 141614 806 261);
 (L 142046 753 392,L 142050 806 262);
 (L 142473 753 397,L 142477 806 263);
 (L 142866 753 402,L 142870 806 264);
 (L 143254 753 407,L 143258 806 265);
 (L 143655 753 412,L 143659 806 266);
 (L 144044 753 417,L 144049 806 267);
 (L 144480 753 422,L 144484 806 268);
 (L 144915 753 427,L 144919 806 269);
 (L 145318 753 432,L 145322 806 270);
 (L 145697 753 437,L 145701 806 271);
 (L 146100 753 442,L 146104 806 272);
 (L 146484 753 447,L 146489 806 273);
 (L 146922 753 452,L 146927 806 274);
 (L 147357 753 457,L 147361 806 275);
 (L 147757 753 462,L 147761 806 276);
 (L 148141 753 467,L 148145 806 277);
 (L 148540 753 472,L 148544 806 278);
 (L 148922 753 477,L 148926 806 279);
 (L 149357 753 482,L 149362 806 280);
 (L 149794 753 487,L 149798 806 281);
 (L 150197 753 492,L 150201 806 282);
 (L 150584 753 497,L 150589 806 283);
 (L 150982 753 502,L 150987 806 284);
 (L 151368 753 507,L 151372 806 285);
 (L 151793 753 512,L 151797 806 286);
 (L 152228 753 517,L 152233 806 287);
 (L 152639 753 522,L 152643 806 288);
 (L 153035 754 0,L 153039 806 289);
 (L 153437 754 5,L 153441 806 290);
 (L 153839 754 10,L 153843 806 291);
 (L 154245 754 15,L 154249 806 292);
 (L 154646 754 20,L 154651 806 293);
 (L 155051 754 25,L 155055 806 294);
 (L 155506 754 30,L 155510 806 295)].
Definition pins q:=nth (Z.to_nat q) nodes (L 0 0 0,L 0 0 0).
Definition mid q:=fst (pins q).
Definition fire q:=snd (pins q).
Definition al q:=let p:=LdOwnerPins.alloc (LdOwnerPins.route q) in L (Stq.id p) (Stq.pg p) (Stq.ix p).
Definition launch st q:=flag st (id (fire q)).
Definition inc a b:=VExprBinOp VBinAdd (op a) (join 4 1 (RV.lit 3 0) (op b)).
Definition row f q:=widthb f (dst q) 4 && widthb f (al q) 1 && widthb f (fire q) 1 &&
 drive f (mid q) 4 (inc (dst q) (al q)) && drive f (src q) 4 (inc (mid q) (fire q)).
Definition pages:=[745;753;754;806;855;856]%nat.
Definition maskb:=Eval vm_compute in map (fun i=>existsb (Nat.eqb i) pages) (seq 0 857).
Lemma checked:let f:=ResultCheck.cache maskb in forallb (fun n=>row f (Z.of_nat n)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma verified q:0<=q<64 -> atwidth (dst q) 4 /\ atwidth (al q) 1 /\ atwidth (fire q) 1 /\
 drives (mid q) 4 (inc (dst q) (al q)) /\ drives (src q) 4 (inc (mid q) (fire q)).
Proof.
 intro Q. pose proof checked as V. cbv zeta in V. rewrite forallb_forall in V.
 specialize (V (Z.to_nat q) ltac:(apply in_seq;lia)). rewrite Z2Nat.id in V by lia.
 unfold row in V. apply andb_prop in V as [V E]. apply andb_prop in V as [V D].
 apply andb_prop in V as [V C]. apply andb_prop in V as [A B].
 exact (conj (width_ok _ _ _ A) (conj (width_ok _ _ _ B) (conj (width_ok _ _ _ C)
  (conj (drive_ok _ _ _ _ D) (drive_ok _ _ _ _ E))))).
Qed.
End PipelineEpochPins.
