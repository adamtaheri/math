import Graph
/- Literal neighbors in the cyclic order from G267.embedding.json.
   Use a balanced lookup tree to keep reduction depth low. -/
namespace Plane267
def rot (u : Nat) : List Nat :=
  if u < 267 then
    if u < 133 then
      if u < 66 then
        if u < 33 then
          if u < 16 then
            if u < 8 then
              if u < 4 then
                if u < 2 then
                  if u < 1 then
                    [4, 48, 49, 50, 52, 70, 71, 248, 250, 251, 229, 223, 224, 180, 179, 185, 207, 206, 204, 27, 26, 8, 6, 5]
                  else
                    [3, 9, 31, 30, 28, 115, 114, 96, 94, 93, 92, 136, 137, 138, 140, 158, 159, 72, 74, 75, 53, 47, 48, 4]
                else
                  if u < 3 then
                    [91, 97, 119, 118, 116, 203, 202, 184, 182, 181, 180, 224, 225, 226, 228, 246, 247, 160, 162, 163, 141, 135, 136, 92]
                  else
                    [1, 4, 13, 12, 11, 9]
              else
                if u < 6 then
                  if u < 5 then
                    [0, 5, 7, 17, 13, 3, 1, 48]
                  else
                    [0, 6, 23, 19, 7, 4]
                else
                  if u < 7 then
                    [0, 8, 22, 23, 5]
                  else
                    [4, 5, 19, 20, 10, 18, 17]
            else
              if u < 12 then
                if u < 10 then
                  if u < 9 then
                    [0, 26, 9, 10, 21, 22, 6]
                  else
                    [1, 3, 11, 14, 10, 8, 26, 25, 31]
                else
                  if u < 11 then
                    [7, 20, 21, 8, 9, 14, 18]
                  else
                    [3, 12, 15, 14, 9]
              else
                if u < 14 then
                  if u < 13 then
                    [3, 13, 16, 15, 11]
                  else
                    [3, 4, 17, 16, 12]
                else
                  if u < 15 then
                    [9, 11, 15, 18, 10]
                  else
                    [11, 12, 16, 18, 14]
          else
            if u < 24 then
              if u < 20 then
                if u < 18 then
                  if u < 17 then
                    [12, 13, 17, 18, 15]
                  else
                    [4, 7, 18, 16, 13]
                else
                  if u < 19 then
                    [7, 10, 14, 15, 16, 17]
                  else
                    [5, 23, 24, 20, 7]
              else
                if u < 22 then
                  if u < 21 then
                    [7, 19, 24, 21, 10]
                  else
                    [8, 10, 20, 24, 22]
                else
                  if u < 23 then
                    [6, 8, 21, 24, 23]
                  else
                    [5, 6, 22, 24, 19]
            else
              if u < 28 then
                if u < 26 then
                  if u < 25 then
                    [19, 23, 22, 21, 20]
                  else
                    [9, 26, 35, 34, 33, 31]
                else
                  if u < 27 then
                    [0, 27, 29, 39, 35, 25, 9, 8]
                  else
                    [0, 204, 203, 115, 28, 45, 41, 29, 26]
              else
                if u < 30 then
                  if u < 29 then
                    [1, 30, 44, 45, 27, 115]
                  else
                    [26, 27, 41, 42, 32, 40, 39]
                else
                  if u < 31 then
                    [1, 31, 32, 43, 44, 28]
                  else
                    if u < 32 then
                      [1, 9, 25, 33, 36, 32, 30]
                    else
                      [29, 42, 43, 30, 31, 36, 40]
        else
          if u < 49 then
            if u < 41 then
              if u < 37 then
                if u < 35 then
                  if u < 34 then
                    [25, 34, 37, 36, 31]
                  else
                    [25, 35, 38, 37, 33]
                else
                  if u < 36 then
                    [25, 26, 39, 38, 34]
                  else
                    [31, 33, 37, 40, 32]
              else
                if u < 39 then
                  if u < 38 then
                    [33, 34, 38, 40, 36]
                  else
                    [34, 35, 39, 40, 37]
                else
                  if u < 40 then
                    [26, 29, 40, 38, 35]
                  else
                    [29, 32, 36, 37, 38, 39]
            else
              if u < 45 then
                if u < 43 then
                  if u < 42 then
                    [27, 45, 46, 42, 29]
                  else
                    [29, 41, 46, 43, 32]
                else
                  if u < 44 then
                    [30, 32, 42, 46, 44]
                  else
                    [28, 30, 43, 46, 45]
              else
                if u < 47 then
                  if u < 46 then
                    [27, 28, 44, 46, 41]
                  else
                    [41, 45, 44, 43, 42]
                else
                  if u < 48 then
                    [1, 53, 55, 56, 57, 48]
                  else
                    [0, 4, 1, 47, 57, 61, 51, 49]
          else
            if u < 57 then
              if u < 53 then
                if u < 51 then
                  if u < 50 then
                    [0, 48, 51, 63, 67, 50]
                  else
                    [0, 49, 67, 66, 52]
                else
                  if u < 52 then
                    [48, 61, 62, 54, 64, 63, 49]
                  else
                    [0, 50, 66, 65, 54, 53, 70]
              else
                if u < 55 then
                  if u < 54 then
                    [1, 75, 69, 70, 52, 54, 58, 55, 47]
                  else
                    [51, 62, 58, 53, 52, 65, 64]
                else
                  if u < 56 then
                    [47, 53, 58, 59, 56]
                  else
                    [47, 55, 59, 60, 57]
            else
              if u < 61 then
                if u < 59 then
                  if u < 58 then
                    [47, 56, 60, 61, 48]
                  else
                    [53, 54, 62, 59, 55]
                else
                  if u < 60 then
                    [55, 58, 62, 60, 56]
                  else
                    [56, 59, 62, 61, 57]
              else
                if u < 63 then
                  if u < 62 then
                    [48, 57, 60, 62, 51]
                  else
                    [51, 61, 60, 59, 58, 54]
                else
                  if u < 64 then
                    [49, 51, 64, 68, 67]
                  else
                    if u < 65 then
                      [51, 54, 65, 68, 63]
                    else
                      [52, 66, 68, 64, 54]
      else
        if u < 99 then
          if u < 82 then
            if u < 74 then
              if u < 70 then
                if u < 68 then
                  if u < 67 then
                    [50, 67, 68, 65, 52]
                  else
                    [49, 63, 68, 66, 50]
                else
                  if u < 69 then
                    [63, 64, 65, 66, 67]
                  else
                    [53, 75, 77, 78, 79, 70]
              else
                if u < 72 then
                  if u < 71 then
                    [0, 52, 53, 69, 79, 83, 73, 71]
                  else
                    [0, 70, 73, 85, 89, 72, 159, 247, 248]
                else
                  if u < 73 then
                    [1, 159, 71, 89, 88, 74]
                  else
                    [70, 83, 84, 76, 86, 85, 71]
            else
              if u < 78 then
                if u < 76 then
                  if u < 75 then
                    [1, 72, 88, 87, 76, 75]
                  else
                    [1, 74, 76, 80, 77, 69, 53]
                else
                  if u < 77 then
                    [73, 84, 80, 75, 74, 87, 86]
                  else
                    [69, 75, 80, 81, 78]
              else
                if u < 80 then
                  if u < 79 then
                    [69, 77, 81, 82, 79]
                  else
                    [69, 78, 82, 83, 70]
                else
                  if u < 81 then
                    [75, 76, 84, 81, 77]
                  else
                    [77, 80, 84, 82, 78]
          else
            if u < 90 then
              if u < 86 then
                if u < 84 then
                  if u < 83 then
                    [78, 81, 84, 83, 79]
                  else
                    [70, 79, 82, 84, 73]
                else
                  if u < 85 then
                    [73, 83, 82, 81, 80, 76]
                  else
                    [71, 73, 86, 90, 89]
              else
                if u < 88 then
                  if u < 87 then
                    [73, 76, 87, 90, 85]
                  else
                    [74, 88, 90, 86, 76]
                else
                  if u < 89 then
                    [72, 89, 90, 87, 74]
                  else
                    [71, 85, 90, 88, 72]
            else
              if u < 94 then
                if u < 92 then
                  if u < 91 then
                    [85, 86, 87, 88, 89]
                  else
                    [2, 92, 101, 100, 99, 97]
                else
                  if u < 93 then
                    [1, 93, 95, 105, 101, 91, 2, 136]
                  else
                    [1, 94, 111, 107, 95, 92]
              else
                if u < 96 then
                  if u < 95 then
                    [1, 96, 110, 111, 93]
                  else
                    [92, 93, 107, 108, 98, 106, 105]
                else
                  if u < 97 then
                    [1, 114, 97, 98, 109, 110, 94]
                  else
                    if u < 98 then
                      [2, 91, 99, 102, 98, 96, 114, 113, 119]
                    else
                      [95, 108, 109, 96, 97, 102, 106]
        else
          if u < 116 then
            if u < 107 then
              if u < 103 then
                if u < 101 then
                  if u < 100 then
                    [91, 100, 103, 102, 97]
                  else
                    [91, 101, 104, 103, 99]
                else
                  if u < 102 then
                    [91, 92, 105, 104, 100]
                  else
                    [97, 99, 103, 106, 98]
              else
                if u < 105 then
                  if u < 104 then
                    [99, 100, 104, 106, 102]
                  else
                    [100, 101, 105, 106, 103]
                else
                  if u < 106 then
                    [92, 95, 106, 104, 101]
                  else
                    [95, 98, 102, 103, 104, 105]
            else
              if u < 111 then
                if u < 109 then
                  if u < 108 then
                    [93, 111, 112, 108, 95]
                  else
                    [95, 107, 112, 109, 98]
                else
                  if u < 110 then
                    [96, 98, 108, 112, 110]
                  else
                    [94, 96, 109, 112, 111]
              else
                if u < 113 then
                  if u < 112 then
                    [93, 94, 110, 112, 107]
                  else
                    [107, 111, 110, 109, 108]
                else
                  if u < 114 then
                    [97, 114, 123, 122, 121, 119]
                  else
                    if u < 115 then
                      [1, 115, 117, 127, 123, 113, 97, 96]
                    else
                      [1, 28, 27, 203, 116, 133, 129, 117, 114]
          else
            if u < 124 then
              if u < 120 then
                if u < 118 then
                  if u < 117 then
                    [2, 118, 132, 133, 115, 203]
                  else
                    [114, 115, 129, 130, 120, 128, 127]
                else
                  if u < 119 then
                    [2, 119, 120, 131, 132, 116]
                  else
                    [2, 97, 113, 121, 124, 120, 118]
              else
                if u < 122 then
                  if u < 121 then
                    [117, 130, 131, 118, 119, 124, 128]
                  else
                    [113, 122, 125, 124, 119]
                else
                  if u < 123 then
                    [113, 123, 126, 125, 121]
                  else
                    [113, 114, 127, 126, 122]
            else
              if u < 128 then
                if u < 126 then
                  if u < 125 then
                    [119, 121, 125, 128, 120]
                  else
                    [121, 122, 126, 128, 124]
                else
                  if u < 127 then
                    [122, 123, 127, 128, 125]
                  else
                    [114, 117, 128, 126, 123]
              else
                if u < 130 then
                  if u < 129 then
                    [117, 120, 124, 125, 126, 127]
                  else
                    [115, 133, 134, 130, 117]
                else
                  if u < 131 then
                    [117, 129, 134, 131, 120]
                  else
                    if u < 132 then
                      [118, 120, 130, 134, 132]
                    else
                      [116, 118, 131, 134, 133]
    else
      if u < 200 then
        if u < 166 then
          if u < 149 then
            if u < 141 then
              if u < 137 then
                if u < 135 then
                  if u < 134 then
                    [115, 116, 132, 134, 129]
                  else
                    [129, 133, 132, 131, 130]
                else
                  if u < 136 then
                    [2, 141, 143, 144, 145, 136]
                  else
                    [1, 92, 2, 135, 145, 149, 139, 137]
              else
                if u < 139 then
                  if u < 138 then
                    [1, 136, 139, 151, 155, 138]
                  else
                    [1, 137, 155, 154, 140]
                else
                  if u < 140 then
                    [136, 149, 150, 142, 152, 151, 137]
                  else
                    [1, 138, 154, 153, 142, 141, 158]
            else
              if u < 145 then
                if u < 143 then
                  if u < 142 then
                    [2, 163, 157, 158, 140, 142, 146, 143, 135]
                  else
                    [139, 150, 146, 141, 140, 153, 152]
                else
                  if u < 144 then
                    [135, 141, 146, 147, 144]
                  else
                    [135, 143, 147, 148, 145]
              else
                if u < 147 then
                  if u < 146 then
                    [135, 144, 148, 149, 136]
                  else
                    [141, 142, 150, 147, 143]
                else
                  if u < 148 then
                    [143, 146, 150, 148, 144]
                  else
                    [144, 147, 150, 149, 145]
          else
            if u < 157 then
              if u < 153 then
                if u < 151 then
                  if u < 150 then
                    [136, 145, 148, 150, 139]
                  else
                    [139, 149, 148, 147, 146, 142]
                else
                  if u < 152 then
                    [137, 139, 152, 156, 155]
                  else
                    [139, 142, 153, 156, 151]
              else
                if u < 155 then
                  if u < 154 then
                    [140, 154, 156, 152, 142]
                  else
                    [138, 155, 156, 153, 140]
                else
                  if u < 156 then
                    [137, 151, 156, 154, 138]
                  else
                    [151, 152, 153, 154, 155]
            else
              if u < 161 then
                if u < 159 then
                  if u < 158 then
                    [141, 163, 165, 166, 167, 158]
                  else
                    [1, 140, 141, 157, 167, 171, 161, 159]
                else
                  if u < 160 then
                    [1, 158, 161, 173, 177, 160, 247, 71, 72]
                  else
                    [2, 247, 159, 177, 176, 162]
              else
                if u < 163 then
                  if u < 162 then
                    [158, 171, 172, 164, 174, 173, 159]
                  else
                    [2, 160, 176, 175, 164, 163]
                else
                  if u < 164 then
                    [2, 162, 164, 168, 165, 157, 141]
                  else
                    if u < 165 then
                      [161, 172, 168, 163, 162, 175, 174]
                    else
                      [157, 163, 168, 169, 166]
        else
          if u < 183 then
            if u < 174 then
              if u < 170 then
                if u < 168 then
                  if u < 167 then
                    [157, 165, 169, 170, 167]
                  else
                    [157, 166, 170, 171, 158]
                else
                  if u < 169 then
                    [163, 164, 172, 169, 165]
                  else
                    [165, 168, 172, 170, 166]
              else
                if u < 172 then
                  if u < 171 then
                    [166, 169, 172, 171, 167]
                  else
                    [158, 167, 170, 172, 161]
                else
                  if u < 173 then
                    [161, 171, 170, 169, 168, 164]
                  else
                    [159, 161, 174, 178, 177]
            else
              if u < 178 then
                if u < 176 then
                  if u < 175 then
                    [161, 164, 175, 178, 173]
                  else
                    [162, 176, 178, 174, 164]
                else
                  if u < 177 then
                    [160, 177, 178, 175, 162]
                  else
                    [159, 173, 178, 176, 160]
              else
                if u < 180 then
                  if u < 179 then
                    [173, 174, 175, 176, 177]
                  else
                    [0, 180, 189, 188, 187, 185]
                else
                  if u < 181 then
                    [0, 224, 2, 181, 183, 193, 189, 179]
                  else
                    if u < 182 then
                      [2, 182, 199, 195, 183, 180]
                    else
                      [2, 184, 198, 199, 181]
          else
            if u < 191 then
              if u < 187 then
                if u < 185 then
                  if u < 184 then
                    [180, 181, 195, 196, 186, 194, 193]
                  else
                    [2, 202, 185, 186, 197, 198, 182]
                else
                  if u < 186 then
                    [0, 179, 187, 190, 186, 184, 202, 201, 207]
                  else
                    [183, 196, 197, 184, 185, 190, 194]
              else
                if u < 189 then
                  if u < 188 then
                    [179, 188, 191, 190, 185]
                  else
                    [179, 189, 192, 191, 187]
                else
                  if u < 190 then
                    [179, 180, 193, 192, 188]
                  else
                    [185, 187, 191, 194, 186]
            else
              if u < 195 then
                if u < 193 then
                  if u < 192 then
                    [187, 188, 192, 194, 190]
                  else
                    [188, 189, 193, 194, 191]
                else
                  if u < 194 then
                    [180, 183, 194, 192, 189]
                  else
                    [183, 186, 190, 191, 192, 193]
              else
                if u < 197 then
                  if u < 196 then
                    [181, 199, 200, 196, 183]
                  else
                    [183, 195, 200, 197, 186]
                else
                  if u < 198 then
                    [184, 186, 196, 200, 198]
                  else
                    if u < 199 then
                      [182, 184, 197, 200, 199]
                    else
                      [181, 182, 198, 200, 195]
      else
        if u < 233 then
          if u < 216 then
            if u < 208 then
              if u < 204 then
                if u < 202 then
                  if u < 201 then
                    [195, 199, 198, 197, 196]
                  else
                    [185, 202, 211, 210, 209, 207]
                else
                  if u < 203 then
                    [2, 203, 205, 215, 211, 201, 185, 184]
                  else
                    [2, 116, 115, 27, 204, 221, 217, 205, 202]
              else
                if u < 206 then
                  if u < 205 then
                    [0, 206, 220, 221, 203, 27]
                  else
                    [202, 203, 217, 218, 208, 216, 215]
                else
                  if u < 207 then
                    [0, 207, 208, 219, 220, 204]
                  else
                    [0, 185, 201, 209, 212, 208, 206]
            else
              if u < 212 then
                if u < 210 then
                  if u < 209 then
                    [205, 218, 219, 206, 207, 212, 216]
                  else
                    [201, 210, 213, 212, 207]
                else
                  if u < 211 then
                    [201, 211, 214, 213, 209]
                  else
                    [201, 202, 215, 214, 210]
              else
                if u < 214 then
                  if u < 213 then
                    [207, 209, 213, 216, 208]
                  else
                    [209, 210, 214, 216, 212]
                else
                  if u < 215 then
                    [210, 211, 215, 216, 213]
                  else
                    [202, 205, 216, 214, 211]
          else
            if u < 224 then
              if u < 220 then
                if u < 218 then
                  if u < 217 then
                    [205, 208, 212, 213, 214, 215]
                  else
                    [203, 221, 222, 218, 205]
                else
                  if u < 219 then
                    [205, 217, 222, 219, 208]
                  else
                    [206, 208, 218, 222, 220]
              else
                if u < 222 then
                  if u < 221 then
                    [204, 206, 219, 222, 221]
                  else
                    [203, 204, 220, 222, 217]
                else
                  if u < 223 then
                    [217, 221, 220, 219, 218]
                  else
                    [0, 229, 231, 232, 233, 224]
            else
              if u < 228 then
                if u < 226 then
                  if u < 225 then
                    [0, 223, 233, 237, 227, 225, 2, 180]
                  else
                    [2, 224, 227, 239, 243, 226]
                else
                  if u < 227 then
                    [2, 225, 243, 242, 228]
                  else
                    [224, 237, 238, 230, 240, 239, 225]
              else
                if u < 230 then
                  if u < 229 then
                    [2, 226, 242, 241, 230, 229, 246]
                  else
                    [0, 251, 245, 246, 228, 230, 234, 231, 223]
                else
                  if u < 231 then
                    [227, 238, 234, 229, 228, 241, 240]
                  else
                    if u < 232 then
                      [223, 229, 234, 235, 232]
                    else
                      [223, 231, 235, 236, 233]
        else
          if u < 250 then
            if u < 241 then
              if u < 237 then
                if u < 235 then
                  if u < 234 then
                    [223, 232, 236, 237, 224]
                  else
                    [229, 230, 238, 235, 231]
                else
                  if u < 236 then
                    [231, 234, 238, 236, 232]
                  else
                    [232, 235, 238, 237, 233]
              else
                if u < 239 then
                  if u < 238 then
                    [224, 233, 236, 238, 227]
                  else
                    [227, 237, 236, 235, 234, 230]
                else
                  if u < 240 then
                    [225, 227, 240, 244, 243]
                  else
                    [227, 230, 241, 244, 239]
            else
              if u < 245 then
                if u < 243 then
                  if u < 242 then
                    [228, 242, 244, 240, 230]
                  else
                    [226, 243, 244, 241, 228]
                else
                  if u < 244 then
                    [225, 239, 244, 242, 226]
                  else
                    [239, 240, 241, 242, 243]
              else
                if u < 247 then
                  if u < 246 then
                    [229, 251, 253, 254, 255, 246]
                  else
                    [2, 228, 229, 245, 255, 259, 249, 247]
                else
                  if u < 248 then
                    [2, 246, 249, 261, 265, 248, 71, 159, 160]
                  else
                    if u < 249 then
                      [0, 71, 247, 265, 264, 250]
                    else
                      [246, 259, 260, 252, 262, 261, 247]
          else
            if u < 258 then
              if u < 254 then
                if u < 252 then
                  if u < 251 then
                    [0, 248, 264, 263, 252, 251]
                  else
                    [0, 250, 252, 256, 253, 245, 229]
                else
                  if u < 253 then
                    [249, 260, 256, 251, 250, 263, 262]
                  else
                    [245, 251, 256, 257, 254]
              else
                if u < 256 then
                  if u < 255 then
                    [245, 253, 257, 258, 255]
                  else
                    [245, 254, 258, 259, 246]
                else
                  if u < 257 then
                    [251, 252, 260, 257, 253]
                  else
                    [253, 256, 260, 258, 254]
            else
              if u < 262 then
                if u < 260 then
                  if u < 259 then
                    [254, 257, 260, 259, 255]
                  else
                    [246, 255, 258, 260, 249]
                else
                  if u < 261 then
                    [249, 259, 258, 257, 256, 252]
                  else
                    [247, 249, 262, 266, 265]
              else
                if u < 264 then
                  if u < 263 then
                    [249, 252, 263, 266, 261]
                  else
                    [250, 264, 266, 262, 252]
                else
                  if u < 265 then
                    [248, 265, 266, 263, 250]
                  else
                    if u < 266 then
                      [247, 261, 266, 264, 248]
                    else
                      [261, 262, 263, 264, 265]
  else []
end Plane267
