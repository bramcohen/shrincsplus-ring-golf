import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell16_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `16_32`. -/
def valT_16_32 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 17 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 13 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 9 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 5 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x336c3e1a6394fe56ba683fd988ef96f9f3347c36e8042103c820b07d7c348
                    else
                      0x138769b41f5b45aca8fadf87ac24a12498d3c0081d9b4ca3634dcda28cf9b
                  else
                    if natLeBool 1 k' then
                      0xd3c80222aacbcb81240e974eedba709142516788fa9520b1563a0799381
                    else
                      0x72633b94c626da158a25e9c13e619215ba2888d5b801acff8b7b45fc41
            else 0
          else
            if natLeBool (k' + 1) 17 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x94817ece94d9fbdd02f3296a9bb1639f9b942961b3f0956966c8f1a6bd922
                      else
                        0x68ec596109dde41f18ff6953d61ff427d8fe6160c6e7ab3d1f5d1524a1b1b
                    else
                      0x4958e65ae563d7caa769f5f28684b98d3fb9521d11bc03d59a6e6d6300716
                  else
                    if natLeBool 13 k' then
                      0x32a75a2b1f93b6d5bc9b82775547906dd29a4f3fb91957c20aef30e292eef
                    else
                      0x227dbbb6dbfd48e4394cab7b28196d1a5434f102efab1bc94019909dd40a3
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x17192815a338b06c39a799849e23589aeb0ad2d866e49991d62464e84a50a
                    else
                      0xf29addcc5de26219d131450f0a851d799105052c4c0b70bd02919805ecad
                  else
                    if natLeBool 9 k' then
                      0x9b66f30ee36b318c79c7dab1bd7f4b52b3c68a833295476c5100a2ed7b57
                    else
                      0x6083788c4a37863e0a083e544210ba7da33967b1cc6c9f377abe424ec36e
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x399160ffaa4cef1fe7f6838ba76c558d877fca775f9ce1027b170f95afdc
                    else
                      0x207dd6b46ce7ce2e649e72ab58dc3fd8244315e99b1d8bcf18bfca949142
                  else
                    if natLeBool 5 k' then
                      0x10ea9ebaf85d83e2b121787c75aafc93b49306dec9732c07b7ffc85030e7
                    else
                      0x7bc55aac3b63bf4546f5f1d07d8b4a4ea18171cb323c467ac15b091b38c
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x2c709708d87fb7e69676a42ad51cb0c116a1ac5a96dca683b298cae7d17
                    else
                      0x9019be67dbb11724d20196402a2da381fc3e405503d7a7da0e212d8a48
                  else
                    if natLeBool 1 k' then
                      0x4c51c8126e63e0af72b48b1104411c2b8ddbc2e546175f8cb4733c58b
                    else
                      0x26b1ca3226184764c9f5b981b5c0179ffa1403046f9a691f1262837
            else 0
        else
          if natLeBool (k' + 1) 17 then
            if natLeBool 8 k' then
              if natLeBool 12 k' then
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      0x58dcbee1d35e0c09f3f8500f9a5e67f5630bab12188b16f3ee0b6333ef0
                    else
                      0x3e108203e7c30d64106834de980acbefe4831088a7ac7f2a595cb136c25
                  else
                    0x2adc43a5bea45c8cb3f65a9c48d18417bf86aa6a0968e2d098d7bf35882
                else
                  if natLeBool 13 k' then
                    0x1d36c6bf3ec047786ce7d0eb08750fdf4039d374020a37e9b736441c75f
                  else
                    0x139c3ac22c39bb67d4b6e3b4d3036d343d5e5ae8562a74d2b05089780e0
              else
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0xced5a93ebcfd16d9fbb3e1eaa3dace67cb4256d258f47f73fc3aa3f7aa
                  else
                    0x856658f0c18057c7a4074c2aece5d28028e6ff24ed6ddaf449c67e2e35
                else
                  if natLeBool 9 k' then
                    0x53c1eaafbf4d1802527870d079dc93c79988191cdf8afc83fab04b9498
                  else
                    0x32d68b2a4b5a8b92c951c953e61518af9cc7f9cffffb1872eb27018ac2
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x1d8697ca8065d0d957b460b8468676176ff451ebe7e0d4973aba624dbc
                  else
                    0x1025eb19a8bab22da40f1ebacc9036470485d1889f159d666219893108
                else
                  if natLeBool 5 k' then
                    0x8180e949fa78bdeaa57fb031724ba5020c6f4227c7ad27c16b8395224
                  else
                    0x3879d48892955e652d7f0e07a67ee9b7710c3969395c4ee8266dd19e8
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x130cb900116afac40edde4dd57ff3e37b2f0cdc04c2655f76779db07a
                  else
                    0x38b8fb3f224a79fefd0aab30490e9d8c05e6c136a34b811948a52757
                else
                  if natLeBool 1 k' then
                    0x19d5953c0c89b5021a35a3a34c00d2e841015546c4bbbb0a6fe3e88
                  else
                    0xedbb05bb96cd7abebc55b63be54826f85c7ab3c4f587c40239e6
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 17 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x25c0f6058d263d459bc1e57811f346ac3bc12bcb7605fbbaad01b2d07
                      else
                        0x1a3c26c31ec1d6ccbb893c3018f4c31f44077f5e2505dbad9eb4c4aba
                    else
                      0x1205897c45fe476e2291cd097307de3e4a57029e3e87d54968fd8cf54
                  else
                    if natLeBool 13 k' then
                      0xc373db2f05ffae2d6237cfdec19cb5e39687ac84fdc72dd2b907a6e6
                    else
                      0x82701932aa14e0ae26f2fc46b62f52375f4ac699ae656e1585c76263
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x5575021cb66af29a0e3905c7edd6f6ea85f7c977663008e883fe905b
                    else
                      0x36c18a81e569ff3a4f27f3d553cae502a663d7a98af841ed07472c55
                  else
                    if natLeBool 9 k' then
                      0x22236584bdf75b51c4f520bbb409ffcc7981c5106c357e0ecbd16b4d
                    else
                      0x149013edd69e0a0215649f79aa19bde8bf828dedc781b273a7a5dcf5
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0xbd7866aedafab94783008b2ea85bf1b58cddbb1aae64cc304a24d7c
                    else
                      0x66a3267faa2a3b2c58bd971c85ffc60d483fc9fcd59ddee6a3f9060
                  else
                    if natLeBool 5 k' then
                      0x32ded05b9640cc6f9a755e9b30c80daee03b6324195e755284e81ff
                    else
                      0x15e05369b93b765148cc612db9a311cfe84b594350459c039f1b664
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x73d5535ee6c585674630a8284a3d3f0f50a3a6c6f2681859ccd650
                    else
                      0x14f058b6209d478e8f9d04b269277be77cd8ed457e33178e731cfc
                  else
                    if natLeBool 1 k' then
                      0x98389f36151bd22f336d10219bfd10f6a24627c49ad18545a21b
                    else
                      0x573a63c3a90df46d3a0cd64c69c193f1500687e22cb96f5079
            else 0
          else
            if natLeBool (k' + 1) 17 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0xe414e438555749bcecf88a59906ca18531c78cda2b5ba6502a48d8
                      else
                        0x9e2e3572dde7bdfbea853a101edd4328e8e764c80f7baeafd44b94
                    else
                      0x6c6e83b34d9306b53726508a7894b42ca9121e6986d9500b2eeb2f
                  else
                    if natLeBool 13 k' then
                      0x4955cd42d67db135b067668636d02ff1c847224b65c6ec6a80c8dc
                    else
                      0x30d2e1ce14d5ede5f9a1603f9c1a88607be3bf14fc32110e894839
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x1fe76d6fb2247877d483d5c9945b2078c9d54dd5cb715b9613fdee
                    else
                      0x1462573e2efaee2144d79588e209dad05d300147f9e74baf8a82f2
                  else
                    if natLeBool 9 k' then
                      0xcab2bdf2ec97e5389b3c24f8c5b3f54b804b178b53cdf3c55e46a
                    else
                      0x79a85bbd8a3460e5f03b40fb0be3f20c1db0fa7d6bd5eefc7505e
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x45c56c1ca1aaeabc5d407f5ce90b1e6a0b84ff7e60050d37e6fd3
                    else
                      0x259b30e62a557517f6fa380dc9911e464a50ea1cb2537c6531e5e
                  else
                    if natLeBool 5 k' then
                      0x1284c83dbd2dc6f15bb7748f1c015e00ff09924e0e2a95e2e0397
                    else
                      0x7e40a731508c9710fe92f116c1fa36c110e6ae6b94a3fd657629
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x2925d5b433d4eda8d83ef45bd2767fa9dc6327e4ac04030cb07c
                    else
                      0x736277dda1865b286528b2de0d45605ec19cf8473584f990fbf
                  else
                    if natLeBool 1 k' then
                      0x349895f8fbdc80974da9c8ce563a8767b1811a7045b9f7c5b6
                    else
                      0x1f31245146a07c92a3fe9fa5f2b88b6a85af0416dc2cab92
            else 0
        else
          if natLeBool (k' + 1) 17 then
            if natLeBool 8 k' then
              if natLeBool 12 k' then
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      0x50bc1b0d29114b306933836d966350563d45bffdb10c8b178163
                    else
                      0x37ea7a7b8bb14ae1022caabe88e3556a3f3e4e67f5ec5667dec8
                  else
                    0x264697680d88decec3c0d55ad9dc2bf3c571b1c82b2955cf0046
                else
                  if natLeBool 13 k' then
                    0x19d935beeaf02f3521a6bd9cb1ebb49d1f53c6712ecf66c11842
                  else
                    0x112ea06e5a3d145139df5b1742b9ef57cd4ef0746c0278476f85
              else
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0xb3596e3fba0fc4b3c8c445559c87c58ab04d865799d19684dc4
                  else
                    0x72647e9bc516abc743f33cb9cef3bdebbf1027b6d7b6defedb3
                else
                  if natLeBool 9 k' then
                    0x46f71322f055d64cee9d5564ee11fd1549d5d01446093156b26
                  else
                    0x2a82c5eb2a9eb4a4bbcac9a5795031a6ac0add202dbcc779c84
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x1854a0bb5028522e6847160582fc38f5bec5c19515beb597ead
                  else
                    0xd15f42ca3fd43f3e45ec4ee190c547e68ceee47c4baf6109e8
                else
                  if natLeBool 5 k' then
                    0x66ddf756d2a8a231ab295453a7475f48a10ff2200f544c7b99
                  else
                    0x2bba1c714346cad517bb69729c9fa0579597fcb894dfcf17ee
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0xe382521986098b774546a0f61fc426684cc59cda4339e8048
                  else
                    0x27d78837e00b8ee251f1f269cdc1af52c2cb788a40c6117a4
                else
                  if natLeBool 1 k' then
                    0x122d4638b8b8be556618bb6d36e7add159bcc0fb402f0132
                  else
                    0xac5fc4cee08929b6357329de176a0a0290ff994f6ec4b
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 17 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x1beb5ceb4e846acb79fda6c91684b99ba674d470306fc9bf3a
                      else
                        0x13559056fd3886d777ad2914750cda2966d27e48644f3f4178
                    else
                      0xd3badae65e6a68d095f4756cd5b5804a631c235129de8cfe9
                  else
                    if natLeBool 13 k' then
                      0x8ef80ada7e659c5ebe9753209e399a343bb01d3cbab61f31d
                    else
                      0x5f0622da14ad1771f1c4b0071e1eb3e44632176a00b9bc0ab
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x3dfc28a21da36773c616694cadef8edad6b34ac8ae96e241e
                    else
                      0x2787ea837a60905368f9c26c419d47a0e839a47c16d44f631
                  else
                    if natLeBool 9 k' then
                      0x188561ae55e4339f6f8820d8dfa42b08d75f9002ae92f514c
                    else
                      0xeb004675fbe3635b51126cbdecc600ad1eb070f271e98718
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x867cd611f2efaa4e21cc33694813ec152bcecc253da09b52
                    else
                      0x48535f0d88060e29d85aa78b3aa21a1e8f4fd5c5415daa63
                  else
                    if natLeBool 5 k' then
                      0x23882ec93f915336d1787d6b3e8f2d90f93d427f3ca3d966
                    else
                      0xf1a7096b2946b890cae74d0c1dd1adce00f6bdebf598f0b
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x4e94d17996d5e97107e6e8219d20c5969a755a7ebb7f27f
                    else
                      0xdc34e61fffc65aa64a02e82d1ba1531172fb8ea0e1b0ce
                  else
                    if natLeBool 1 k' then
                      0x647741631f932d36e6ab23f6af532249da585ab2cbce7
                    else
                      0x3b8bcf7671cfdcdedfbc919f26c0cadbf1152152e03
            else 0
          else
            if natLeBool (k' + 1) 17 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x9a4c99235343451baac623afd7ab15fae081cba4d5cf085
                      else
                        0x6ada7066d152be391e54d5cf4594704f39df2ceaaf35d1c
                    else
                      0x49229c0d629481fc99e138a8088c0000a109ea3e13b62b5
                  else
                    if natLeBool 13 k' then
                      0x316265a41c80e03dc92ffddde4f8427327d81ce583bce18
                    else
                      0x20d2d14dd9c45029dd500a17b4683af7a825ddb074bc746
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x15694a041064babcb9f06d4db0ce2eb3bdadfdc3f987a5e
                    else
                      0xda7baff0a6345ebf1c08a704cc3bfd6d008eb1fca3cc8a
                  else
                    if natLeBool 9 k' then
                      0x8786d8d16468f5417264c6a8c818d4559187899fed6654
                    else
                      0x512dc423097a743b6d5d368937c5560b0c7179c573e0c1
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x2e754b06edb8e3549464764cd3f3896d8de1fadd8631ee
                    else
                      0x18fc2e1fa250a84231e13633959ec15cd6122b76e0f7c3
                  else
                    if natLeBool 5 k' then
                      0xc465fec1b08dd346238bd809334f6c61d0db8d357c677
                    else
                      0x537bf3a46dc4a62415c7a4ae77ecc9d95feeab160cb75
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x1b262422b1fa4f5b477e727e3ace9494e21ef247a3e74
                    else
                      0x4c15f501511078b894cc23326d73722e7642ce4c0254
                  else
                    if natLeBool 1 k' then
                      0x22b680510264f3d6ea7fb3ff0f2773fa4523843b725
                    else
                      0x1491d2e67bde7056daa43032f87c5e32aa91940b7
            else 0
        else
          if natLeBool (k' + 1) 17 then
            if natLeBool 8 k' then
              if natLeBool 12 k' then
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      0x354f20d972802723090a6f1e5a0da8b42a916cc0eafae
                    else
                      0x24eb80920166c998764fb95c2dfa26fb89e690e752c1b
                  else
                    0x1945956a5da6dcc627644f0e697cc06a8d552d33e92ed
                else
                  if natLeBool 13 k' then
                    0x1110f5e7d9c3f138a7d3b5a93e23964d6fe41fb734aa5
                  else
                    0xb581edb3775206ea537aca3dc702958b9da2d68463aa
              else
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0x766982a426a16cda83c7fc19fe0cf95e5be1ddccc42a
                  else
                    0x4b86c45163b9556acddc53ed6eda4f627feb07d1686e
                else
                  if natLeBool 9 k' then
                    0x2edaf224d47f9fdc2d3924c70ace41006430a8ec6c5c
                  else
                    0x1c11cac91d95f21c12f15cfd1338be3daa3f6c59453a
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x1011096eda07bdb6aa4291348966e48b6098be17ae3c
                  else
                    0x8a46678d7ee3aafcdba1a40e32503f7bcec6ff94eb4
                else
                  if natLeBool 5 k' then
                    0x43f31a82c4c6808956a798b3db45173062b5088209c
                  else
                    0x1ce4d1d415f1ca7b161ff4f440819da3e565c8c4be3
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x966d57a3a228a1fadf6c7d19e3c3d1aba178c4315a
                  else
                    0x1a6151d9e2b5873b8d0848ca3402bc66a47bbf678c
                else
                  if natLeBool 1 k' then
                    0xc09ceba6cc50814897dcda6acd2b7d82f9948554
                  else
                    0x71b7007e68a0affdbb49e36d7417370b3fe10f
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 17 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x1276aacef3fb856816cd8c428681d42c1ae30c8ed24
                      else
                        0xcc9f5f559edfb767d6d3268a61c9aa3e1834d25ea7
                    else
                      0x8c15ab4f65b30f851c7771324cfad401ce65262ffa
                  else
                    if natLeBool 13 k' then
                      0x5e9d45f302a8ecec80e081e72f8a673832362255d0
                    else
                      0x3ee6d125076e9f916e263b7946fffc0acca31c2e9b
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x290af0ed75acc3102356ac2a2e9df11d0f88f296a7
                    else
                      0x1a2ed0fce707f18514b6ead996c35fc6bb65707c32
                  else
                    if natLeBool 9 k' then
                      0x103f1fda36a7864205c1747bb28f24852aec60ff07
                    else
                      0x9bc24074aa6627752d71d020b360f3bc8c53e2544
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x592d03e88e07d8c10c3a1275ebf3683252a3f04a8
                    else
                      0x2ffb3da487d1fc5591e0f405c092e7de341b0d4bd
                  else
                    if natLeBool 5 k' then
                      0x17963a3ecb3bc0cd612924b87f23c143e56a81899
                    else
                      0xa08d1ad5c75d723aaa136130f9a8e88624c94226
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x3447840ddcfbfd400f4d7393cb0202c723e553b9
                    else
                      0x92e3ff36d8900dd6e8729e07f3131b3ac43e77c
                  else
                    if natLeBool 1 k' then
                      0x430cbf6d45cc347749b936accd4ee64d022131
                    else
                      0x276dbdacb25b894a904e6adfeb112d6ef1c4
            else 0
          else
            if natLeBool (k' + 1) 17 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x6748ffae8d6c346d9daff71876fb94c4f48723e3
                      else
                        0x476fafd5eafb86f716961324e21abb129d657afc
                    else
                      0x30d612cfc14b19ce48014f8674dd9fb4fdd70884
                  else
                    if natLeBool 13 k' then
                      0x20f0a306b24c23164044c3a5b4c5f6f80d51ecfb
                    else
                      0x15df198dc2b5d4e3cb132bdb4c111485a5da7ea5
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0xe411a816d342502adc869ba706f967eb9f05b4f
                    else
                      0x9157fdd5dc52df7ea6b0310e38ab8075936855a
                  else
                    if natLeBool 9 k' then
                      0x5a1b9cd662eee6209b50a316f5aec8b01557f2c
                    else
                      0x35f53467a790b77368556098e1a4dfe9531d1ea
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x1ee1ed28a0f8b521fa1d9e1eb1d80b1f8dca8ca
                    else
                      0x109e9d175406605b02c00da7ba280a3345559b2
                  else
                    if natLeBool 5 k' then
                      0x82da24921a3c68be4b16a66df10a7ce716b4e2
                    else
                      0x37cf526778cf56f65bfb31c792e7462ea13ea4
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x1245b13a1ee4289cce6f8911498ac01c24680e
                    else
                      0x33af86f88780bcaf64728644046c618111b64
                  else
                    if natLeBool 1 k' then
                      0xef7d8ee20b1bcbc36afbfd66c46bc162a17
                    else
                      0x0
            else 0
        else
          if natLeBool (k' + 1) 17 then
            if natLeBool 8 k' then
              if natLeBool 12 k' then
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      0x23a9b454326fec02629d39a66769ef0188bf9f
                    else
                      0x188f76490c1b75de814197cbea0461a6489f81
                  else
                    0x10b617458621cf3db584c09b6be3088f934d28
                else
                  if natLeBool 13 k' then
                    0xb36758ae44f959595b4069297071a3b708675
                  else
                    0x766acf7d6670b943521899aed50b6f012084a
              else
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0x4ca795c8f5a5bbe14975856f7b5893c88fd7a
                  else
                    0x3077425aa4ccca2feded025269e284c2e09e5
                else
                  if natLeBool 9 k' then
                    0x1dc3fdebf0fee3cb714b8c04078ce2170fee8
                  else
                    0x119ec054cc44fc333be878505ca450eb57173
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x9f06ba474f633567dada0735a3f9db569a75
                  else
                    0x53f303ec7af5ede2080ee7139eea43d423c6
                else
                  if natLeBool 5 k' then
                    0x2833c110a4330f5c4d6286cbe55681555093
                  else
                    0x106ebe6ec8e5da766b97f53a9d0c6e333632
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x4f897525a85cc28b671384b7aa5d6f9ea21
                  else
                    0xb86db0b864089c534b441178c9fd686e5b
                else
                  if natLeBool 1 k' then
                    0x223cd6c523b5a8f365f56332a5d58e251
                  else
                    0x0
          else 0
  else 0

theorem seed_ok_16_32 :
    ((List.range (16 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (16 - k')) (valT_16_32 11 k')) = true := by
  decide +kernel

theorem blk0_ok_16_32 :
    checkBlockStep fullLow 16 32 0 (valT_16_32 0) (valT_16_32 1) = true := by
  decide +kernel

theorem blk1_ok_16_32 :
    checkBlockStep fullLow 16 32 1 (valT_16_32 1) (valT_16_32 2) = true := by
  decide +kernel

theorem blk2_ok_16_32 :
    checkBlockStep fullLow 16 32 2 (valT_16_32 2) (valT_16_32 3) = true := by
  decide +kernel

theorem blk3_ok_16_32 :
    checkBlockStep fullLow 16 32 3 (valT_16_32 3) (valT_16_32 4) = true := by
  decide +kernel

theorem blk4_ok_16_32 :
    checkBlockStep fullLow 16 32 4 (valT_16_32 4) (valT_16_32 5) = true := by
  decide +kernel

theorem blk5_ok_16_32 :
    checkBlockStep fullLow 16 32 5 (valT_16_32 5) (valT_16_32 6) = true := by
  decide +kernel

theorem blk6_ok_16_32 :
    checkBlockStep fullLow 16 32 6 (valT_16_32 6) (valT_16_32 7) = true := by
  decide +kernel

theorem blk7_ok_16_32 :
    checkBlockStep fullLow 16 32 7 (valT_16_32 7) (valT_16_32 8) = true := by
  decide +kernel

theorem blk8_ok_16_32 :
    checkBlockStep fullLow 16 32 8 (valT_16_32 8) (valT_16_32 9) = true := by
  decide +kernel

theorem blk9_ok_16_32 :
    checkBlockStep fullLow 16 32 9 (valT_16_32 9) (valT_16_32 10) = true := by
  decide +kernel

theorem blk10_ok_16_32 :
    checkBlockStep fullLow 16 32 10 (valT_16_32 10) (valT_16_32 11) = true := by
  decide +kernel

theorem blk_all_ok_16_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 16 32 b (valT_16_32 b) (valT_16_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_16_32
  · exact blk1_ok_16_32
  · exact blk2_ok_16_32
  · exact blk3_ok_16_32
  · exact blk4_ok_16_32
  · exact blk5_ok_16_32
  · exact blk6_ok_16_32
  · exact blk7_ok_16_32
  · exact blk8_ok_16_32
  · exact blk9_ok_16_32
  · exact blk10_ok_16_32

theorem root_ok_16_32 :
    ((List.range (16 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_16_32 0 k') (Cell16_32.scalar0_16_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_16_32 :
    checkCellRadii fullLow 16 32 valT_16_32 Cell16_32.rad16_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(16, 32)`. -/
theorem cellScalar_ok_16_32 :
    checkCellScalar fullLow 16 32 valT_16_32 Cell16_32.scalar0_16_32 Cell16_32.rad16_32 = true :=
  cellScalar_of_parts seed_ok_16_32 blk_all_ok_16_32 root_ok_16_32 rad_ok_16_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell16_32.rad16_32` for Product cell `(16, 32)`. -/
theorem fullRadius_16_32 {b : ℕ} (hb : b < 11)
    (s : Fin 16 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_16_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell16_32.rad16_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 16 ≤ 28)
    cellScalar_ok_16_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(16, 32)` (`k = 1`, `i = 15`). -/
theorem scalarRootBound_16_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 16 => nuLawProd (1 : Fin 3) 16 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 16)
      Cell16_32.L16_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 16 ≤ 28) Cell16_32.V16_32 fullLow_template_le
    (cellScalar_ok_16_32 :
      checkCellScalar fullLow 16 (Event.width (1 : Fin 3))
        valT_16_32 Cell16_32.scalar0_16_32 Cell16_32.rad16_32 = true)

end

#print axioms seed_ok_16_32
#print axioms blk0_ok_16_32
#print axioms blk1_ok_16_32
#print axioms blk2_ok_16_32
#print axioms blk3_ok_16_32
#print axioms blk4_ok_16_32
#print axioms blk5_ok_16_32
#print axioms blk6_ok_16_32
#print axioms blk7_ok_16_32
#print axioms blk8_ok_16_32
#print axioms blk9_ok_16_32
#print axioms blk10_ok_16_32
#print axioms blk_all_ok_16_32
#print axioms root_ok_16_32
#print axioms rad_ok_16_32
#print axioms cellScalar_ok_16_32
#print axioms fullRadius_16_32
#print axioms scalarRootBound_16_32
end Uniform2754.ChainDetailed.Product
